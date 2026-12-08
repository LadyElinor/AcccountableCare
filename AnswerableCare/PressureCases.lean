import AnswerableCare.CareUnderPressure
import AnswerableCare.Cases

/-! # Care under pressure, worked cases

Amounts and times are illustrative. Each scenario calls the public assessment
operation on the same fictitious award used in the main case collection. -/

namespace AnswerableCare.PressureCases
open CareUnderPressure

def award := Cases.award
def initial : Duty.Case := {Cases.initial with nextReview := 6}
def credit (s : Duty.Case) (time source amount : Nat) :=
  Duty.verifyBalance s ⟨award,⟨time,source,amount⟩⟩
def owing := credit initial 0 15 0

def direction : Instruction := ⟨award,51,100⟩
def alternate : Instruction := ⟨award,83,100⟩
def appeal : Appeal := ⟨direction,11,true⟩

def authority (root : Nat) : Authority := ⟨42,7,root,root+100,0,8,0⟩
def origins : List Origin := [⟨direction.route,11,0⟩,⟨alternate.route,12,0⟩]
def file := RouteFile.open award origins ([11,18,19].map authority)
def confirmation (i : Instruction) (root : Nat) (effective filed through : Tick) : RouteCheck :=
  ⟨50,root,root+100,effective,filed,.confirmation i through (.independentRegister 71)⟩
def verified := confirmation direction 18 1 1 7
def otherVerified := confirmation alternate 18 1 1 7
def objection : RouteCheck := ⟨31,19,119,1,2,.challenge direction.route⟩
def contested := (file.record verified).record objection
def ruling (verdict : Verdict) (issued : Tick := 3) : Review := ⟨objection,4,issued,issued,61,verdict⟩

def window (now : Tick) : Window := ⟨now,now+1,12⟩
def examine (s : Duty.Case) (f : RouteFile) (now : Tick) (a : Appeal := appeal)
    (alt : Option Instruction := none) : Outcome := assess s 3 a f (window now) alt
def stepOf (o : Outcome) := o.assessment?.map Assessment.primary
def nominationOf (o : Outcome) := o.assessment?.map Assessment.nomination
def assigned (o : Outcome) (owner : Office) (act : Action) (time : Schedule) : Bool :=
  o.assessment?.any (fun r => r.assignments.contains ⟨owner,act,time⟩)
def hasOfficeJob (o : Outcome) (owner : Office) (job : Duty.TaskKind) : Bool :=
  o.assessment?.any (fun r => r.caseJobs.contains ⟨owner,job⟩)

theorem forwarding_or_repeating_a_claim_creates_no_corroboration :
    let selfReport := confirmation direction 11 1 1 7
    let forwarded := {appeal with presenter := 24}
    let repeated := {verified with statement := .confirmation direction 7 .repeatedAppeal}
    stepOf (examine owing (file.record selfReport) 2 forwarded) = some .checkRoute ∧
    stepOf (examine owing (file.record repeated) 2) = some .checkRoute ∧
    stepOf (examine owing (file.record verified) 2 forwarded) = some .readyForApproval := by decide

theorem an_authority_must_cover_the_channel_person_and_matter :
    let wrongFile := RouteFile.open award origins [{authority 18 with caseId := 43}]
    let wrongPerson := RouteFile.open award origins [{authority 18 with person := 9}]
    let unknownOrigins := RouteFile.open award [] [authority 18]
    stepOf (examine owing (wrongFile.record verified) 2) = some .checkRoute ∧
    stepOf (examine owing (wrongPerson.record verified) 2) = some .checkRoute ∧
    stepOf (examine owing (file.record {verified with channel := 119}) 2) = some .checkRoute ∧
    stepOf (examine owing (unknownOrigins.record verified) 2) = some .checkRoute := by decide

theorem an_unverified_tip_gets_a_reader_and_an_independent_disposition :
    let tip := {objection with root := 77, channel := 177}
    let book := (file.record verified).record tip
    let result := examine owing book 2
    let review := {ruling .uphold with challenge := tip}
    stepOf result = some .readyForApproval ∧ assigned result 4 (.checkTip tip) (.byTime 3) ∧
    stepOf (examine owing (book.recordReview owing review) 3) = some .challengedRoute ∧
    assigned (examine owing (book.recordReview owing {review with verdict := .dismiss}) 3)
      4 (.checkTip tip) (.byTime 4) = false := by decide

theorem discovering_an_alternative_preserves_the_record_and_cannot_backdate_its_verification :
    let original := (RouteFile.open award [⟨direction.route,11,0⟩] [authority 19]).record objection
    let expanded := (original.recordOrigin ⟨alternate.route,12,3⟩).enroll {authority 18 with knownAt := 3}
    let stale := expanded.record otherVerified
    let current := stale.record (confirmation alternate 18 3 3 6)
    nominationOf (examine owing stale 3 appeal (some alternate)) = some .noCandidate ∧
    nominationOf (examine owing current 3 appeal (some alternate)) = some (.submit alternate) ∧
    assigned (examine owing current 3 appeal (some alternate)) 4 (.reviewChallenge objection) (.byTime 4) := by decide

theorem a_challenge_survives_calendar_expiry_and_a_changed_remainder :
    let afterTerm := contested.record (confirmation direction 18 7 7 12)
    let remaining := {direction with amount := 60}
    let book := contested.record (confirmation remaining 18 2 2 12)
    let c := credit owing 2 16 40
    stepOf (examine owing afterTerm 9) = some .challengedRoute ∧
    stepOf (examine c book 3 {appeal with instruction := remaining}) = some .challengedRoute ∧
    assigned (examine c book 3 {appeal with instruction := remaining}) 4 (.reviewChallenge objection) (.byTime 4) := by decide

theorem only_a_timely_independent_disposition_clears_its_exact_challenge :
    let wrong := {ruling .dismiss with challenge := {objection with root := 18}}
    let lateFiled := {ruling .dismiss with filed := 5}
    let closed := contested.recordReview owing lateFiled
    let another := {objection with recordId := 32, issued := 4, filed := 4}
    stepOf (examine owing (contested.recordReview owing {ruling .dismiss with reviewer := 3}) 4) = some .challengedRoute ∧
    stepOf (examine owing (contested.recordReview owing wrong) 4) = some .challengedRoute ∧
    stepOf (examine owing closed 4) = some .challengedRoute ∧
    stepOf (examine owing closed 5) = some .readyForApproval ∧
    stepOf (examine owing (closed.record another) 5) = some .challengedRoute := by decide

theorem review_ties_stay_open_and_a_later_ruling_can_resolve_them :
    let upheld := contested.recordReview owing (ruling .uphold)
    let tied := upheld.recordReview owing (ruling .dismiss)
    let final := tied.recordReview owing (ruling .dismiss 4)
    challengeState upheld.reviews objection 3 = .sustained ∧
    challengeState tied.reviews objection 3 = .open ∧
    stepOf (examine owing tied 3) = some .challengedRoute ∧
    stepOf (examine owing final 4) = some .readyForApproval ∧
    stepOf (examine owing final 8) = some .checkRoute := by decide

theorem a_new_reviewer_cannot_backdate_or_erase_a_predecessors_work :
    let moved := Duty.appointReviewer owing ⟨42,5,4,6,true,true,4,77⟩
    let cleared := contested.recordReview owing (ruling .dismiss)
    let revised := cleared.recordReview moved {ruling .uphold 5 with reviewer := 6}
    stepOf (examine moved cleared 4) = some .readyForApproval ∧
    stepOf (examine moved (contested.recordReview moved {ruling .dismiss with reviewer := 6}) 4) = some .challengedRoute ∧
    stepOf (examine moved revised 5) = some .challengedRoute := by decide

theorem exact_credit_surplus_and_a_missing_receipt_produce_different_work :
    let overpaid := examine (credit owing 1 16 110) contested 2
    let exactCredit := examine (credit owing 1 16 100) contested 2
    stepOf (examine initial (file.record verified) 2) = some .checkBalance ∧
    stepOf overpaid = some .reconcileExcess ∧ assigned overpaid 3 .reconcileExcess (.byTime 3) ∧
    stepOf exactCredit = some .exactCredit ∧ assigned exactCredit 4 (.reviewChallenge objection) (.byTime 3) ∧
    hasOfficeJob exactCredit 4 .investigateRule := by decide

theorem a_future_receipt_or_settlement_cannot_change_the_earlier_balance :
    let futureCredit := credit owing 8 16 100
    let mixed := Cases.conflicting
    let settled := Duty.reconcileBalance mixed (Cases.balanceOrder [Cases.zero,Cases.full] 100)
    stepOf (examine futureCredit (file.record verified) 2) = some .readyForApproval ∧
    stepOf (examine futureCredit (file.record verified) 8) = some .exactCredit ∧
    stepOf (examine settled (file.record verified) 5) = some .checkBalance ∧
    stepOf (examine settled (file.record verified) 6) = some .exactCredit := by decide

theorem an_unavailable_history_or_foreign_matter_receives_no_case_details :
    let foreignAward := {award with caseId := 43}
    let foreignClaim := {appeal with instruction := {direction with award := foreignAward}}
    let moved := Duty.transfer owing (Cases.transferTo owing 8 3 5)
    examine owing file 2 foreignClaim = .foreignAward ∧
    examine moved file 2 = .needDatedCase 3 ∧ examine moved file 3 = .referToPayer 8 ∧
    examine owing (RouteFile.open foreignAward [] []) 2 =
      .needRouteFile 3 (.byTime 3) (Duty.jobs owing 2) := by decide

theorem both_deadlines_and_a_missed_appointment_keep_a_named_owner :
    let book := file.record verified
    let due := assess owing 3 appeal book ⟨5,8,10⟩
    let shelter := assess owing 3 appeal contested ⟨2,3,3⟩
    let missed := assess owing 3 appeal contested ⟨3,2,9⟩
    let boundary := assess owing 3 appeal contested ⟨3,4,3⟩
    assigned due 3 (.seekApproval direction) (.escalateNow 5) ∧
    assigned shelter 4 (.reviewChallenge objection) (.escalateNow 5) ∧
    assigned missed 3 .seekAlternative (.escalateNow 5) ∧
    assigned boundary 3 .seekAlternative (.opportunityReached 5) := by decide

theorem an_alternate_can_advance_while_the_original_objection_stays_owned :
    let book := contested.record otherVerified
    let result := examine owing book 2 appeal (some alternate)
    nominationOf result = some (.submit alternate) ∧
    assigned result 3 (.seekApproval alternate) (.byTime 3) ∧
    assigned result 4 (.reviewChallenge objection) (.byTime 3) ∧
    hasOfficeJob result 3 .verifyPayment ∧ Duty.delivery owing = .outstanding := by decide

theorem competing_verified_routes_require_one_selection :
    let book := (file.record verified).record otherVerified
    let result := examine owing book 2 appeal (some alternate)
    nominationOf result = some (.chooseOne [direction,alternate]) ∧
    assigned result 3 (.selectOne [direction,alternate]) (.byTime 3) ∧
    assigned result 3 (.seekApproval direction) (.byTime 3) = false ∧
    assigned result 3 (.seekApproval alternate) (.byTime 3) = false := by decide

theorem a_changed_amount_needs_fresh_positive_evidence :
    let c := credit owing 2 16 40
    let rest := {direction with amount := 60}
    let book := file.record verified
    stepOf (examine c book 3) = some .checkAmount ∧
    stepOf (examine c book 3 {appeal with instruction := rest}) = some .checkRoute ∧
    stepOf (examine c (book.record (confirmation rest 18 2 2 5)) 3 {appeal with instruction := rest}) =
      some .readyForApproval := by decide

theorem ordinary_verification_continues_after_the_person_leaves :
    let left := Duty.depart owing 1
    let book := file.record verified
    examine left book 2 = examine owing book 2 ∧
    Duty.mayInitiateContact left Cases.leaveChoices 3 2 = false := by decide

def proposal : Judgment.Proposal := ⟨42,1,.routineCare,⟨false,0,[],true⟩⟩
def grounds (i : Instruction) : PaymentGrounds := ⟨i,{proposal,routineBasis := some 88},⟨proposal,true,true⟩⟩
def mandate (i : Instruction) : PaymentMandate := ⟨i,⟨3,proposal,1,5,none⟩,none⟩

theorem approval_requires_the_same_payment_grounds_and_a_live_exact_mandate :
    let book := file.record verified
    let grant := mandate direction
    mayApprove owing 3 appeal book (window 2) none (grounds direction) (some grant) = true ∧
    mayApprove owing 3 appeal book (window 2) none (grounds alternate) (some grant) = false ∧
    mayApprove owing 3 appeal book (window 2) none (grounds direction) (some (mandate alternate)) = false ∧
    mayApprove owing 3 appeal book (window 2) none (grounds direction)
      (some {grant with mandate := {grant.mandate with revokedAt := some 2}}) = false ∧
    Duty.delivery owing = .outstanding := by decide

theorem two_verified_routes_need_a_recorded_choice_before_approval :
    let book := (file.record verified).record otherVerified
    let choice : Selection := ⟨[(direction,verified),(alternate,otherVerified)],alternate,2,91⟩
    let grant := mandate alternate
    let approve := fun selected => mayApprove owing 3 appeal book (window 2) (some alternate)
      (grounds alternate) (some {grant with selection := selected})
    approve none = false ∧ approve (some choice) = true ∧
    approve (some {choice with considered := [(alternate,otherVerified),(alternate,otherVerified)]}) = false ∧
    approve (some {choice with chosen := direction}) = false ∧
    approve (some {choice with decidedAt := 3}) = false := by decide

private def approveChoice (s : Duty.Case) (book : RouteFile) (now : Tick)
    (request chosen : Instruction) (hint : Option Instruction) (choice : Option Selection) : Bool :=
  mayApprove s s.payer {appeal with instruction := request} book (window now) hint (grounds chosen)
    (some {(mandate chosen) with selection := choice})

theorem omitting_a_verified_alternative_cannot_unlock_either_destination :
    let both := (file.record verified).record otherVerified
    approveChoice owing both 2 direction direction (some alternate) none = false ∧
    approveChoice owing both 2 direction direction none none = false ∧
    approveChoice owing both 2 alternate alternate none none = false ∧
    nominationOf (examine owing both 2) = some (.chooseOne [direction, alternate]) := by decide

theorem a_choice_requires_its_evidence_to_have_been_filed_by_the_decision :
    let delayed := confirmation alternate 18 1 3 7
    let both := (file.record verified).record delayed
    let choice : Selection := ⟨[(direction,verified),(alternate,delayed)],alternate,1,91⟩
    let approve := fun selected => approveChoice owing both 3 direction alternate none (some selected)
    approve choice = false ∧
    approve {choice with decidedAt := 3} = true ∧
    approve {choice with decidedAt := 3, considered := [(direction,verified),(alternate,otherVerified)]} = false ∧
    approve {choice with decidedAt := 3, considered := [(direction,delayed),(alternate,verified)]} = false := by decide

theorem later_clearance_and_a_later_balance_cannot_validate_an_earlier_selection :
    let both := (contested.record otherVerified).recordReview owing (ruling .dismiss 3)
    let choice : Selection := ⟨[(direction,verified),(alternate,otherVerified)],direction,2,91⟩
    let approve := fun s sel => approveChoice s both 4 direction direction none (some sel)
    let noEarlyBalance := credit initial 4 15 0
    approve owing choice = false ∧ approve owing {choice with decidedAt := 3} = true ∧
    approve noEarlyBalance {choice with decidedAt := 3} = false ∧
    approve noEarlyBalance {choice with decidedAt := 4} = true := by decide

theorem all_three_candidates_require_exact_coverage_regardless_of_order_or_duplicates :
    let third : Instruction := {direction with destination := 97}
    let thirdReport := confirmation third 18 3 3 7
    let book := (((file.recordOrigin ⟨third.route,13,0⟩).record thirdReport).record otherVerified).record verified
    let duplicate := {verified with recordId := 61}
    let reordered := (((file.recordOrigin ⟨third.route,13,0⟩).record verified).record otherVerified).record thirdReport
    let options := [(third,thirdReport),(direction,verified),(alternate,otherVerified)]
    let choice : Selection := ⟨options,third,3,92⟩
    let approve := fun b sel => approveChoice owing b 4 direction third (some alternate) (some sel)
    nominationOf (examine owing (book.record duplicate) 4) = some (.chooseOne [direction,alternate,third]) ∧
    approve book choice = true ∧ approve reordered choice = true ∧
    approve book {choice with considered := options.drop 1} = false ∧
    approve book {choice with considered := (third,thirdReport) :: options} = false ∧
    approve book {choice with decidedAt := 2} = false ∧
    approveChoice owing book 4 direction alternate none
      (some ⟨[(direction,verified),(alternate,otherVerified)],alternate,2,93⟩) = false := by decide

theorem an_existing_mandate_is_rechecked_against_later_evidence :
    let yes := file.record verified
    let grant := some (mandate direction)
    mayApprove owing 3 appeal yes (window 1) none (grounds direction) grant = true ∧
    mayApprove owing 3 appeal contested (window 2) none (grounds direction) grant = false ∧
    mayApprove (credit owing 2 16 100) 3 appeal yes (window 2) none (grounds direction) grant = false ∧
    mayApprove owing 3 appeal (contested.record otherVerified) (window 2) (some alternate)
      (grounds alternate) (some (mandate alternate)) = true := by decide

theorem late_payment_can_remain_owed_after_the_opportunity_has_passed :
    let w : Window := ⟨3,4,3⟩
    let book := file.record verified
    let result := assess owing 3 appeal book w
    mayApprove owing 3 appeal book w none (grounds direction) (some (mandate direction)) = true ∧
    assigned result 3 (.seekApproval direction) (.opportunityReached 5) ∧
    Duty.delivery owing = .outstanding := by decide

theorem diversion_can_reach_a_third_party :
    shortfall 100 80 = 0 ∧ shortfall (100 - 30) 80 = 10 ∧ shortfall (100 - 20) 80 = 0 := by decide

theorem the_same_funding_gap_can_land_on_different_people :
    ∃ a b : Nat × Nat, a.1 + a.2 = 100 - 30 ∧ b.1 + b.2 = 100 - 30 ∧
      shortfall a.1 40 = 0 ∧ shortfall a.2 40 = 10 ∧
      shortfall b.1 40 = 10 ∧ shortfall b.2 40 = 0 :=
  ⟨(40,30),(30,40),by decide⟩

end AnswerableCare.PressureCases
