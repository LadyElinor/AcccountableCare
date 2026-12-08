import AnswerableCare.Duty
import AnswerableCare.Practice
import AnswerableCare.PublicRecord

namespace AnswerableCare.Cases
open Standing Duty Judgment Practice PublicRecord

def award : Award := ⟨42,7,100⟩
def initial : Case := {award, payer := 3, nextReview := 10, inquiryOwner := 4, escalationOwner := 5}
def entry (id tick amount : Nat) : Ledger.Entry Nat := ⟨tick,id,amount⟩
def accept (s : Case) (e : Ledger.Entry Nat) : Case := verifyBalance s ⟨award,e⟩
def full := entry 14 4 100
def zero := entry 15 4 0
def left := step initial (.leave 2)
def paid := accept left full
def accessReport : AccessAccount := ⟨7,42,31,5,"I could not use the credit.",.difficulty⟩
def reported := step paid (.volunteer accessReport)
def otherReport : AccessAccount := ⟨7,42,32,7,"The credit arrived after I lost the room.",.other⟩
def leaveChoices : List Choice := [
  ⟨⟨7,3,.receiveAward,42⟩,1,10,.agreed,some true,some true,.noLinkedBenefit⟩,
  ⟨⟨7,3,.conversation,42⟩,1,10,.declined,none,none,.unassessed⟩]

def check (subject : Subject) (evidence time : Nat) (finding : InquiryResult) : InquiryCheck :=
  ⟨42,4,true,subject,⟨time,evidence,finding⟩,time⟩
def searchComplete := check .search 18 6 .noFurtherCases
def closed := reviewRule paid searchComplete

def transferTo (s : Case) (target : Office) (time due : Tick) : Transfer :=
  ⟨42,s.payer,target,some target,true,time,due⟩

theorem offices_start_separate :
    openCase award 3 4 5 10 = some initial ∧ openCase award 3 3 5 10 = none := by decide

theorem leave_and_accept_the_award :
    permits leaveChoices ⟨7,3,.receiveAward,42⟩ 5 = true ∧
    mayInitiateContact left leaveChoices 3 5 = false ∧
    delivery left = .unknown ∧ jobs left 5 = [⟨3,.verifyPayment⟩,⟨4,.investigateRule⟩] := by decide

theorem payment_without_a_personal_verdict :
    delivery paid = .exactCredit ∧ paid.accounts = [] ∧ jobs paid 5 = [⟨4,.investigateRule⟩] := by decide

theorem listening_changes_the_offices_work :
    delivery reported = .exactCredit ∧ reported.accounts = [accessReport] ∧
    jobs reported 5 = [⟨3,.reviewAccess⟩,⟨4,.investigateRule⟩] ∧
    mayInitiateContact reported leaveChoices 3 5 = false := by decide

theorem a_return_reopens_payment_work :
    let returned := accept reported (entry 17 7 0)
    delivery returned = .outstanding ∧
    jobs returned 7 = [⟨3,.verifyPayment⟩,⟨3,.reviewAccess⟩,⟨4,.investigateRule⟩] := by decide

theorem a_handoff_can_succeed_without_testimony :
    let moved := transfer left (transferTo left 8 3 9)
    moved.payer = 8 ∧ moved.nextReview = 9 ∧ jobs moved 5 = [⟨8,.verifyPayment⟩,⟨4,.investigateRule⟩] := by decide

theorem maria_can_refuse_and_still_have_standing :
    let s : Scope := ⟨9,1,.conversation,8⟩
    answerAt [⟨s,0,2,.declined,none,none,.unassessed⟩] s 1 = some .declined ∧
    hasStanding ⟨false,false,false,false⟩ := ⟨by decide, True.intro⟩

theorem usable_guide_and_private_voting_require_separate_evidence :
    independentBallotAvailable ⟨some 9,some true,some false,some true⟩ = some true ∧
    independentBallotAvailable ⟨some 9,some true,some true,some true⟩ = some false ∧
    independentBallotAvailable ⟨some 9,some true,none,none⟩ = none := by decide

theorem releasing_own_claim_preserves_another (a b : Person) (distinct : a ≠ b) :
    let losses : List Person := [a,b]
    b ∈ losses.filter (· != a) := by
  have h : b ≠ a := Ne.symm distinct
  simp [h]

theorem wrong_speaker_cannot_supply_an_account :
    hear paid {accessReport with fromPerson := 11} = paid := by decide

theorem unanswered_objection_at_deadline :
    heard ⟨1,1,1,some 2,none,none,none,3,true,false⟩ = false ∧
    heard ⟨1,1,1,some 2,some 3,some 1,some 12,3,true,true⟩ = false ∧
    heard ⟨1,1,1,some 1,some 2,some 1,none,3,true,false⟩ = false := by decide

def contact (caseId issued expires : Nat) : Choice :=
  ⟨⟨7,3,.conversation,caseId⟩,issued,expires,.agreed,some true,some true,.noLinkedBenefit⟩

theorem grant_only_reaches_the_named_case :
    let grant := contact 42 1 10
    let other := {initial with award := {award with caseId := 43}}
    record [] grant = some [grant] ∧ mayInitiateContact initial [grant] 3 4 = true ∧
    mayInitiateContact other [grant] 3 4 = false := by decide

theorem conflicting_choices_wait_for_a_new_choice :
    let yes := contact 42 3 10
    let no := {yes with answer := .declined}
    let fresh := contact 42 4 5
    mayInitiateContact initial [yes,no] 3 3 = false ∧
    mayInitiateContact initial [no,yes] 3 3 = false ∧
    mayInitiateContact initial [yes,yes] 3 3 = true ∧
    mayInitiateContact initial [fresh,no,yes] 3 5 = true ∧
    mayInitiateContact initial [yes,no,fresh] 3 6 = false := by decide

theorem returning_is_possible_by_the_persons_own_choice :
    let back := resumeParticipation left ⟨42,7,6⟩
    let fresh := contact 42 6 10
    mayInitiateContact back (fresh :: leaveChoices) 3 7 = true ∧
    mayInitiateContact left (fresh :: leaveChoices) 3 7 = false ∧
    step back (.leave 2) = back := by decide

theorem return_cannot_revive_an_old_permission :
    let old := contact 42 1 10
    let back := resumeParticipation left ⟨42,7,6⟩
    mayInitiateContact initial [old] 3 1 = true ∧ mayInitiateContact back [old] 3 7 = false ∧
    resumeParticipation left ⟨42,7,1⟩ = left := by decide

theorem exit_and_return_replays_respect_their_effective_dates :
    let back := resumeParticipation left ⟨42,7,6⟩
    let firstReturn := resumeParticipation initial ⟨42,7,6⟩
    depart firstReturn 2 = back ∧ resumeParticipation back ⟨42,7,6⟩ = back ∧
    (depart firstReturn 6).takingPart = false ∧
    (resumeParticipation (depart initial 6) ⟨42,7,6⟩).takingPart = false := by decide

theorem voluntary_shift_requires_free_task_specific_assent :
    let offer : ShiftOffer := ⟨3,7,42,12,.noLinkedBenefit⟩
    let consent : Choice := ⟨shiftScope offer,1,3,.agreed,some true,some true,.noLinkedBenefit⟩
    voluntarilyAssigned offer [consent] 2 = true ∧
    voluntarilyAssigned {offer with terms := .owed ⟨true,false⟩}
      [{consent with terms := .owed ⟨true,false⟩}] 2 = false ∧
    voluntarilyAssigned {offer with terms := .owed ⟨true,false⟩} [consent] 2 = false ∧
    voluntarilyAssigned offer [{consent with freeToDecline := none}] 2 = false ∧
    voluntarilyAssigned {offer with task := 13} [consent] 2 = false := by decide

def conflicting := accept (accept initial full) zero
def balanceOrder (basis : List (Ledger.Entry Nat)) (amount : Nat) : DecisionPacket Nat :=
  ⟨award,4,true,⟨4,6,81,basis,amount⟩⟩

theorem conflicting_balances_keep_both_duties_in_either_order :
    let reversed := accept (accept initial zero) full
    delivery conflicting = .disputed ∧ jobs conflicting 7 = jobs reversed 7 ∧
    jobs conflicting 7 = [⟨3,.verifyPayment⟩,⟨4,.reconcilePayment⟩,⟨4,.investigateRule⟩] ∧
    accept conflicting full = conflicting := by decide

theorem settlement_requires_the_complete_conflict_basis :
    let resolved := reconcileBalance conflicting (balanceOrder [zero,full] 100)
    delivery (reconcileBalance conflicting (balanceOrder [full] 100)) = .disputed ∧
    delivery resolved = .exactCredit ∧ resolved.receipts = conflicting.receipts ∧
    delivery (accept resolved (entry 16 4 40)) = .disputed ∧
    delivery (accept conflicting (entry 20 8 100)) = .disputed := by decide

theorem incompatible_adjudications_also_need_resolution :
    let first := balanceOrder [zero,full] 100
    let second : DecisionPacket Nat := {first with decision := {first.decision with evidence := 82, value := 0}}
    let both := reconcileBalance (reconcileBalance conflicting first) second
    let later : DecisionPacket Nat := {first with decision := {first.decision with evidence := 83, issued := 7}}
    delivery both = .disputed ∧ delivery (reconcileBalance both later) = .exactCredit := by decide

theorem wrong_case_or_person_cannot_settle_a_balance :
    verifyBalance initial ⟨{award with person := 11},full⟩ = initial ∧
    reconcileBalance conflicting {balanceOrder [zero,full] 100 with award := {award with caseId := 43}} =
      conflicting ∧
    reconcileBalance conflicting {balanceOrder [zero,full] 100 with office := 3} = conflicting := by decide

theorem completed_search_keeps_each_prior_obligation :
    let a := check (.correction 91) 11 4 .correctionOutstanding
    let b := check (.correction 92) 12 5 .correctionOutstanding
    let searched := reviewRule (reviewRule (reviewRule paid a) b) searchComplete
    let cleared := check (.correction 91) 19 7 .correctionsVerified
    let later := reviewRule searched cleared
    jobs searched 7 = [⟨4,.followCorrection 91⟩,⟨4,.followCorrection 92⟩] ∧
    jobs later 8 = [⟨4,.followCorrection 92⟩] ∧ a ∈ later.checks ∧ cleared ∈ later.checks ∧
    reviewRule later (check (.correction 92) 25 8 .noFurtherCases) = later := by decide

theorem a_contested_search_cannot_close_the_inquiry :
    let uncertain := check .search 27 6 .inconclusive
    let first := reviewRule closed uncertain
    let second := reviewRule (reviewRule paid uncertain) searchComplete
    jobs first 7 = [⟨4,.reconcileFinding .search⟩] ∧ jobs second 7 = jobs first 7 := by decide

theorem conflicting_findings_stay_open_and_preserve_their_sources :
    let a := check (.correction 91) 21 5 .correctionOutstanding
    let b := check (.correction 91) 22 5 .correctionsVerified
    let first := reviewRule (reviewRule closed a) b
    let second := reviewRule (reviewRule closed b) a
    let disposition : InquiryResolution :=
      ⟨.correction 91, ⟨award,4,true,⟨5,7,29,[a.finding,b.finding],.overturned⟩⟩⟩
    let reviewed := reconcileInquiry first disposition
    jobs first 7 = [⟨4,.reconcileFinding (.correction 91)⟩] ∧ jobs first 7 = jobs second 7 ∧
    jobs reviewed 8 = [] ∧ a ∈ reviewed.checks ∧ b ∈ reviewed.checks ∧
    disposition ∈ reviewed.inquiryDecisions := by decide

theorem the_paying_office_cannot_close_its_own_inquiry :
    let conflicted := {paid with inquiryOwner := paid.payer}
    reviewRule conflicted {searchComplete with office := paid.payer} = conflicted := by decide

theorem handoffs_preserve_review_and_accepted_deadlines :
    let successful := transfer paid (transferTo paid 8 7 9)
    transfer paid (transferTo paid 4 7 9) = paid ∧
    transfer paid (transferTo paid 8 7 12) = paid ∧ successful.payer = 8 ∧
    hasPaid successful 3 = true ∧ eligibleReviewer successful 4 = true ∧
    (reviewRule successful searchComplete).checks = [searchComplete] := by decide

theorem escalation_can_appoint_a_fresh_reviewer :
    let moved := transfer paid (transferTo paid 8 7 9)
    let assign : Appointment := ⟨42,5,4,6,true,true,8,27⟩
    let fresh := appointReviewer moved assign
    appointReviewer moved {assign with acceptedBy := 3} = moved ∧
    fresh.inquiryOwner = 6 ∧ fresh.appointments = [assign] ∧
    reviewRule fresh {searchComplete with office := 6} = fresh ∧
    jobs (reviewRule fresh {searchComplete with office := 6, issued := 9}) 9 = [] := by decide

theorem an_unclassified_account_keeps_a_reader_after_closure :
    let filed := step closed (.volunteer otherReport)
    let read : Reading := ⟨otherReport,4,8,33,.reviewedWithoutReferral⟩
    jobs filed 7 = [⟨4,.readAccount 32⟩] ∧ jobs (recordReading filed read) 8 = [] ∧
    jobs (recordReading filed {read with result := .referAccess}) 8 = [⟨3,.reviewAccess⟩] ∧
    mayInitiateContact filed leaveChoices 3 7 = false ∧ filed.accounts = [otherReport] := by decide

theorem a_verified_inquiry_can_close_while_access_still_needs_work :
    jobs (reviewRule reported searchComplete) 7 = [⟨3,.reviewAccess⟩] := by decide

theorem overdue_work_escalates_and_a_revised_date_leaves_a_record :
    let revised : ReviewPlan := ⟨42,5,10,11,13,41,42⟩
    let waiting := setReviewPlan initial revised
    jobs initial 9 = openJobs initial ∧
    jobs initial 10 = openJobs initial ++ [⟨5,.escalateReview⟩] ∧
    waiting.nextReview = 13 ∧ waiting.plans = [revised] ∧ openJobs waiting = openJobs initial ∧
    setReviewPlan initial {revised with authorizedBy := 3} = initial ∧ jobs closed 20 = [] := by decide

theorem nonrepayment_cannot_exclude_an_eligible_request :
    basicCareResponse ⟨false,false,false,true⟩ .established = .offer ∧
    basicCareResponse ⟨false,false,false,true⟩ .needsReview = .reviewWithOffice ∧
    basicCareResponse ⟨false,false,false,false⟩ .established = .keepOfferOpen := by decide

theorem deadline_conventions_agree_for_predecision_reviews (t : Tick) :
    effectiveReview ⟨false,false,false,true,t,t⟩ = false ∧ opportunity t t = false := by
  simp [effectiveReview, opportunity]

theorem changes_to_the_approved_plan_require_a_new_warrant :
    let p : Proposal := ⟨42,1,.authorize,⟨false,0,[],true⟩⟩
    let e : Evidence := {proposal := p,hazard := some 1,interventionFit := some 2}
    let m : Mandate := ⟨3,p,0,5,none⟩
    let changed : Proposal := {p with plan := {p.plan with benefit := 12}}
    mayProceed ⟨3,p,1⟩ e ⟨p,true,true⟩ (some m) = true ∧
    mayProceed ⟨3,changed,1⟩ {e with proposal := changed} ⟨changed,true,true⟩ (some m) = false ∧
    mayProceed ⟨3,changed,1⟩ e ⟨changed,true,true⟩ (some {m with approved := changed}) = false := by decide

theorem case_receipts_and_search_findings_remain_inspectable :
    let noMore := reviewRule paid (check .search 18 6 .noFurtherCases)
    let otherSource := reviewRule paid (check .search 99 6 .noFurtherCases)
    noMore ≠ otherSource ∧ (accept paid zero).receipts = [zero,full] := by decide

theorem reading_has_to_address_the_actual_account :
    let s := hear closed otherReport
    let different := {otherReport with description := "A different account."}
    let r : Reading := ⟨different,4,8,33,.reviewedWithoutReferral⟩
    recordReading s r = s ∧ recordReading s {r with account := otherReport, reader := 3} = s := by decide

end AnswerableCare.Cases
