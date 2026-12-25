import AnswerableCare.Cases

namespace AnswerableCare.CascadeTransfer
open Duty

/-- A handoff may shorten review time. It cannot move the deadline later,
change the inquiry or escalation office, or alter evidence of delivery. -/
theorem preserves_limits (s : Case) (t : Transfer) :
    (transfer s t).nextReview ≤ s.nextReview ∧
    (transfer s t).inquiryOwner = s.inquiryOwner ∧
    (transfer s t).escalationOwner = s.escalationOwner ∧
    delivery (transfer s t) = delivery s := by
  unfold transfer
  split
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    exact ⟨valid.1.1.2, rfl, rfl, rfl⟩
  · exact ⟨Nat.le_refl _, rfl, rfl, rfl⟩

def moved : Case := transfer Cases.left (Cases.transferTo Cases.left 8 3 9)

theorem invalid_handoffs_keep_original_owner :
    transfer Cases.left { (Cases.transferTo Cases.left 8 3 9) with acceptedBy := none } =
      Cases.left ∧
    transfer Cases.left (Cases.transferTo Cases.left 8 3 11) = Cases.left ∧
    transfer Cases.left (Cases.transferTo Cases.left 5 3 9) = Cases.left := by decide

theorem other_award_cannot_close_work :
    verifyBalance moved ⟨{ Cases.award with caseId := 43 }, Cases.full⟩ = moved ∧
    jobs moved 9 = [⟨8, .verifyPayment⟩, ⟨4, .investigateRule⟩, ⟨5, .escalateReview⟩] := by decide

theorem exact_credit_leaves_an_escalatable_inquiry :
    let paid := Cases.accept moved Cases.full
    delivery paid = .exactCredit ∧ paid.nextReview = 9 ∧ paid.inquiryOwner = 4 ∧
    paid.escalationOwner = 5 ∧ jobs paid 8 = [⟨4, .investigateRule⟩] ∧
    jobs paid 9 = [⟨4, .investigateRule⟩, ⟨5, .escalateReview⟩] ∧
    mayInitiateContact paid Cases.leaveChoices 8 5 = false := by decide

end AnswerableCare.CascadeTransfer
