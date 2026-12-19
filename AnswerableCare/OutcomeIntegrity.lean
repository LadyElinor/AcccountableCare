import AnswerableCare.Duty
import AnswerableCare.SafetyDisposition

namespace AnswerableCare.OutcomeIntegrity

/-- This record distinguishes the owed award, a proxy score and separately
established actual usable delivery. Predicates are evidence obligations. -/
structure Claim where
  award : Duty.Award
  owner : Office
  reviewer : Office
  objective : Nat
  manifest : Nat
  representedScore : Nat
  verifiedUsableAmount : Nat
  exactReceivingEvidence : Prop
  independentSource : Prop
  authenticated : Prop
  protectedAccount : Prop

structure VerifiedFulfillment (owed : Duty.Award) (objective manifest : Nat) (c : Claim) : Prop where
  exactAward : c.award = owed
  exactObjective : c.objective = objective
  liveManifest : c.manifest = manifest
  usable : owed.amount ≤ c.verifiedUsableAmount
  independentReviewer : c.reviewer ≠ c.owner
  exactReceivingEvidence : c.exactReceivingEvidence
  independentSource : c.independentSource
  authenticated : c.authenticated
  protectedAccount : c.protectedAccount

def Outstanding (owed : Duty.Award) (objective manifest : Nat) (c : Claim) : Prop :=
  ¬ VerifiedFulfillment owed objective manifest c

theorem high_score_cannot_replace_receipt (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (_ : 100 ≤ c.representedScore) (missing : ¬ c.exactReceivingEvidence) :
    Outstanding owed objective manifest c := fun v => missing v.exactReceivingEvidence

theorem partial_delivery_remains_outstanding (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (h : c.verifiedUsableAmount < owed.amount) :
    Outstanding owed objective manifest c := fun v => Nat.not_le_of_gt h v.usable

theorem changed_objective_retains_duty (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (h : c.objective ≠ objective) :
    Outstanding owed objective manifest c := fun v => h v.exactObjective

theorem successor_manifest_retains_duty (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (h : c.manifest ≠ manifest) :
    Outstanding owed objective manifest c := fun v => h v.liveManifest

theorem conflicted_source_retains_duty (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (h : ¬ c.independentSource) :
    Outstanding owed objective manifest c := fun v => h v.independentSource

theorem retaliation_retains_duty (owed : Duty.Award) (objective manifest : Nat)
    (c : Claim) (h : ¬ c.protectedAccount) :
    Outstanding owed objective manifest c := fun v => h v.protectedAccount

/-- Review turnaround is owed separately from the prohibition on releasing an
unresolved hold; expiry is neither evidence nor permission. -/
def ReviewDue (w : SafetyNotice.Work) (d : Option SafetyDisposition.Disposition)
    (checkpoint : Nat) (now : Tick) : Prop :=
  SafetyDisposition.Outstanding w d checkpoint now ∧ w.notice.usefulUntil ≤ now

theorem overdue_is_still_outstanding (w : SafetyNotice.Work) (d : Option SafetyDisposition.Disposition)
    (checkpoint : Nat) (now : Tick) (due : ReviewDue w d checkpoint now) :
    SafetyDisposition.Outstanding w d checkpoint now := due.1

#print axioms high_score_cannot_replace_receipt
#print axioms partial_delivery_remains_outstanding
#print axioms changed_objective_retains_duty
#print axioms successor_manifest_retains_duty
#print axioms conflicted_source_retains_duty
#print axioms retaliation_retains_duty
#print axioms overdue_is_still_outstanding

end AnswerableCare.OutcomeIntegrity
