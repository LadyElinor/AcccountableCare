import AnswerableCare.SafetyNotice

namespace AnswerableCare.SafetyDisposition
open SafetyNotice

/-- A reviewable disposition is a separate object from the report and its
mutable work status. The predicates for authentication, reason-giving and
nonretaliation are obligations, not facts proved here. -/
structure Disposition where
  notice : Notice
  checkpoint : Nat
  reviewerA : Office
  reviewerB : Office
  issued : Tick
  expires : Tick
  authenticated : Prop
  authorityConcurred : Prop
  reasoned : Prop
  nonretaliation : Prop

structure Cleared (w : Work) (d : Disposition) (current : Nat) (now : Tick) : Prop where
  exactNotice : d.notice = w.notice
  live : d.checkpoint = current
  independentA : d.reviewerA ≠ w.dutyOwner
  independentB : d.reviewerB ≠ w.dutyOwner
  distinct : d.reviewerA ≠ d.reviewerB
  timely : w.notice.received ≤ d.issued ∧ d.issued ≤ now ∧ now < d.expires
  authenticated : d.authenticated
  authorityConcurred : d.authorityConcurred
  reasoned : d.reasoned
  protectedReporter : d.nonretaliation

/-- An unresolved or unverified notice remains a review obligation. No assertion
of materiality or mutable resolved flag is needed to preserve the hold. -/
def Outstanding (w : Work) (d : Option Disposition) (current : Nat) (now : Tick) : Prop :=
  ∀ disposition, d = some disposition → ¬ Cleared w disposition current now

theorem missing_disposition_retains_work (w : Work) (current : Nat) (now : Tick) :
    Outstanding w none current now := by
  intro d h
  contradiction

theorem changed_status_does_not_clear (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : ¬ d.authenticated) :
    ¬ Cleared { w with resolved := true } d current now := fun e => h e.authenticated

theorem unrelated_notice_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : d.notice ≠ w.notice) :
    ¬ Cleared w d current now := fun e => h e.exactNotice

theorem stale_disposition_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : d.checkpoint ≠ current) :
    ¬ Cleared w d current now := fun e => h e.live

theorem same_reviewer_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : d.reviewerA = d.reviewerB) :
    ¬ Cleared w d current now := fun e => e.distinct h

theorem owner_control_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : d.reviewerA = w.dutyOwner) :
    ¬ Cleared w d current now := fun e => e.independentA h

theorem retaliation_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : ¬ d.nonretaliation) :
    ¬ Cleared w d current now := fun e => h e.protectedReporter

theorem expired_disposition_blocks (w : Work) (d : Disposition) (current : Nat)
    (now : Tick) (h : d.expires ≤ now) :
    ¬ Cleared w d current now := fun e => Nat.not_lt_of_ge h e.timely.2.2

theorem overdue_unknown_notice_still_outstanding (w : Work) (current : Nat) (now : Tick)
    (late : w.notice.usefulUntil ≤ now) :
    Outstanding w none current now ∧ w.notice.usefulUntil ≤ now :=
  ⟨missing_disposition_retains_work w current now, late⟩

#print axioms missing_disposition_retains_work
#print axioms changed_status_does_not_clear
#print axioms unrelated_notice_blocks
#print axioms stale_disposition_blocks
#print axioms same_reviewer_blocks
#print axioms owner_control_blocks
#print axioms retaliation_blocks
#print axioms expired_disposition_blocks
#print axioms overdue_unknown_notice_still_outstanding

end AnswerableCare.SafetyDisposition
