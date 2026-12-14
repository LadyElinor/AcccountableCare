import AnswerableCare.Standing

namespace AnswerableCare.Intake
open Standing

/-- A new application, before entitlement is decided. Reopen with a fresh
revision if the question or the evidence under review changes. -/
structure Request where
  person : Person
  caseId : Nat
  revision : Nat
  deriving DecidableEq, Repr

structure Finding where
  request : Request
  reviewed : Tick
  through : Tick
  result : Need
  deriving DecidableEq, Repr

/-- A disputed finding stays available for examination. A proxy can prompt
inquiry even if the office has no current individual finding. -/
structure File where
  pastSpend : Option Nat
  pastVisits : Option Nat
  individual : Option Finding
  disputed : Bool
  deriving DecidableEq, Repr

def assessedNeed (q : Request) (now : Tick) (f : File) : Need :=
  match f.individual with
  | none => .needsReview
  | some r =>
    if r.request == q && r.reviewed ≤ now && now ≤ r.through && !f.disputed
    then r.result else .needsReview

def respond (q : Request) (now : Tick) (n : Neighbor) (f : File) : Response :=
  basicCareResponse n (assessedNeed q now f)

theorem past_use_alone_cannot_decide (q : Request) (now : Tick) (n : Neighbor)
    (spend visits : Option Nat) (d : Bool) (asked : n.requestsCare = true) :
    respond q now n ⟨spend, visits, none, d⟩ = .reviewWithOffice := by
  simp [respond, assessedNeed, basicCareResponse, asked]

theorem changing_proxies_preserves_response (q : Request) (now : Tick) (n : Neighbor)
    (f : File) (spend visits : Option Nat) :
    respond q now n {f with pastSpend := spend, pastVisits := visits} = respond q now n f := rfl

theorem disputed_finding_gets_review (q : Request) (now : Tick) (n : Neighbor) (f : File)
    (asked : n.requestsCare = true) :
    respond q now n {f with disputed := true} = .reviewWithOffice := by
  cases h : f.individual <;> simp [respond, assessedNeed, h, basicCareResponse, asked]

theorem wrong_request_cannot_decide (q : Request) (now : Tick) (r : Finding)
    (other : r.request ≠ q) (spend visits : Option Nat) (d : Bool) :
    assessedNeed q now ⟨spend, visits, some r, d⟩ = .needsReview := by
  have mismatch : (r.request == q) = false := beq_eq_false_iff_ne.mpr other
  simp [assessedNeed, mismatch]

theorem same_history_can_have_different_results :
    let q : Request := ⟨7, 42, 2⟩
    let n : Neighbor := ⟨false, false, false, true⟩
    let file := fun (need : Need) =>
      (⟨some 0, some 0, some ⟨q, 4, 6, need⟩, false⟩ : File)
    respond q 6 n (file .established) = .offer ∧
    respond q 6 n (file .ineligible) = .giveReasonsAndAppeal ∧
    respond q 7 n (file .established) = .reviewWithOffice ∧
    respond q 3 n (file .ineligible) = .reviewWithOffice := by decide

end AnswerableCare.Intake
