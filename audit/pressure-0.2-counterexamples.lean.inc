namespace AnswerableCare.PriorPressureAudit
open CareUnderPressure
private def award : Duty.Award := ⟨42,7,100⟩
private def opened : Duty.Case := {award,payer := 3,inquiryOwner := 4,escalationOwner := 5,nextReview := 6}
private def credit (s : Duty.Case) (atTime amount : Nat) :=
  Duty.verifyBalance s ⟨award,⟨atTime,1,amount⟩⟩
private def owing := credit opened 0 0
private def claim : Appeal := ⟨⟨award,51,100⟩,11,true⟩
private def c (src first last : Nat) (f : Finding) : RouteCheck := ⟨claim.instruction,src,true,first,last,f⟩
theorem expiry_can_clear_an_unanswered_objection :
    let yes := c 18 1 10 .confirmed
    let no := c 19 1 2 .challenged
    screen owing 3 claim [18,19] 2 [yes,no] = .checkRoute ∧
    screen owing 3 claim [18,19] 3 [yes,no] = .readyForApproval := by decide
theorem forwarding_can_convert_self_corroboration_into_approval :
    let words := c 11 1 10 .confirmed
    screen owing 3 claim [11] 2 [words] = .checkRoute ∧
    screen owing 3 {claim with source := 12} [11] 2 [words] = .readyForApproval := by decide
theorem a_different_amount_can_escape_the_same_destination_warning :
    let partialCredit := credit owing 2 40
    let rest := {claim with instruction := {claim.instruction with amount := 60}}
    let yes := {c 18 1 10 .confirmed with instruction := rest.instruction}
    screen partialCredit 3 rest [18,19] 2 [yes,c 19 1 10 .challenged] = .readyForApproval := by decide
theorem future_and_excess_credit_can_look_like_a_settled_case :
    screen (credit owing 9 100) 3 claim [] 2 [] = .nothingDue ∧
    screen (credit owing 1 110) 3 claim [] 2 [] = .nothingDue ∧
    followUp owing .nothingDue 2 3 10 = none := by decide
theorem filing_for_approval_has_no_followup :
    screen owing 3 claim [18] 2 [c 18 1 10 .confirmed] = .readyForApproval ∧
    followUp owing .readyForApproval 2 3 10 = none := by decide
theorem routine_review_can_miss_the_existing_deadline :
    followUp owing .checkRoute 5 8 10 = some (.checkBy 3 8) := by decide
theorem a_foreign_award_gets_this_cases_payer :
    let other := {claim with instruction := {claim.instruction with award := {award with caseId := 99}}}
    screen owing 3 other [] 2 [] = .referToPayer ∧
    followUp owing .referToPayer 2 3 10 = some (.checkBy 3 3) := by decide
theorem two_ready_directions_can_draw_on_one_balance :
    let alt := {claim with instruction := {claim.instruction with destination := 83}}
    let checks := [c 18 1 10 .confirmed,{c 19 1 10 .confirmed with instruction := alt.instruction}]
    screen owing 3 claim [18,19] 2 checks = .readyForApproval ∧
    screen owing 3 alt [18,19] 2 checks = .readyForApproval := by decide
end AnswerableCare.PriorPressureAudit
