import AnswerableCare.Retry

namespace AnswerableCare.DecisionReview
open Retry CareUnderPressure

/-- A retrospective check may explain an earlier failure but cannot
    justify a retry at a time before the check was seen. -/
theorem timely_basis (s : Duty.Case) (old : Attempt) (c : Check) (p : Papers)
    (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds)
    (h : eligible s old c p a f w g = true) :
    c.attempt = old ∧ old.submitted ≤ c.seen ∧ c.seen ≤ w.now ∧
      (c.finding = .terminalFailure ∨ c.finding = .sameKeyOnly) := by
  have basis := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simp only [safeBasis, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at basis
  exact ⟨basis.1.1.1.1.1, basis.1.1.1.1.2, basis.1.1.1.2, basis.2⟩

theorem disputed_blocks_retry (s : Duty.Case) (old : Attempt) (c : Check) (p : Papers)
    (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds)
    (h : c.finding = .conflict) :
    eligible s old c p a f w g = false := by simp [eligible, safeBasis, h]

end AnswerableCare.DecisionReview
