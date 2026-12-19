import AnswerableCare.Retry
import AnswerableCare.PressureCases

namespace AnswerableCare.RetryCases
open Retry CareUnderPressure PressureCases

def next := Duty.transfer owing (Cases.transferTo owing 8 3 6)
def prior : Attempt := ⟨17,direction,2⟩
def seen (k : Finding) : Check := ⟨prior,3,5,k⟩
def fresh : Papers :=
  ⟨prior,1,seen .sameKeyOnly,4,⟨direction,⟨8,proposal,3,5,none⟩,none⟩⟩
def ok (s : Duty.Case) (c : Check) (p : Papers) (w : Window := window 4) :=
  eligible s prior c p appeal (file.record verified) w (grounds direction)
def test (k : Finding) := ok next (seen k) {fresh with basis := seen k}

theorem all_provider_outcomes :
    [Finding.unknown, .settled, .conflict, .terminalFailure, .sameKeyOnly].map test =
      [false,false,false,true,true] := by decide

theorem current_authority_alone_is_insufficient :
    mayApprove next 8 appeal (file.record verified) (window 4) none (grounds direction)
      (some fresh.grant) = true ∧ test .unknown = false := by decide

theorem replay_controls :
    ok next fresh.basis {fresh with tenure := 0} = false ∧
    ok next fresh.basis {fresh with issued := 2} = false ∧
    ok next fresh.basis {fresh with attempt := {prior with key := 18}} = false ∧
    ok next fresh.basis {fresh with grant := mandate direction} = false ∧
    ok next (seen .settled) fresh = false ∧
    ok next fresh.basis fresh ⟨4,3,7⟩ = false := by decide

theorem evidence_must_cover_this_attempt_and_window :
    let check := fun c => ok next c {fresh with basis := c}
    check {fresh.basis with seen := 2} = false ∧
    check {fresh.basis with through := 4} = false ∧
    check {fresh.basis with attempt := {prior with instruction := alternate}} = false ∧
    ok next fresh.basis {fresh with grant := {fresh.grant with mandate :=
      {fresh.grant.mandate with revokedAt := some 4}}} = false ∧
    ok next fresh.basis fresh ⟨4,5,5⟩ = false ∧
    ok next fresh.basis fresh ⟨4,5,6⟩ = true := by decide

theorem delayed_record_changes_work :
    let later := credit next 5 22 100
    review later (window 4) = some (8,6,12,.byTime 5,[⟨8,.verifyPayment⟩,⟨4,.investigateRule⟩]) ∧
    review later (window 5) = some (8,6,12,.escalateNow 5,[⟨4,.investigateRule⟩]) ∧
    ok later fresh.basis fresh ⟨5,5,7⟩ = false ∧
    review next (window 6) = some (8,6,12,.escalateNow 5,
      [⟨8,.verifyPayment⟩,⟨4,.investigateRule⟩,⟨5,.escalateReview⟩]) := by
  repeat' apply And.intro
  all_goals decide

theorem balance_and_challenge_still_matter :
    let conflict := credit (credit next 4 60 0) 4 61 100
    ok conflict fresh.basis fresh = false ∧
    ok (credit next 4 60 40) fresh.basis fresh = false ∧
    eligible next prior fresh.basis fresh appeal contested (window 4) (grounds direction) = false := by decide

end AnswerableCare.RetryCases
