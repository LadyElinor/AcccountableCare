import AnswerableCare.Standing

namespace AnswerableCare.SafetyNotice

/-- A notice creates work, not a finding that the allegation is true. -/
structure Notice where
  caseId : Nat
  speaker : Person
  subject : Nat
  received : Tick
  usefulUntil : Tick
  deriving DecidableEq, Repr

structure Work where
  notice : Notice
  reviewer : Office
  escalation : Office
  dutyOwner : Office
  resolved : Bool
  deriving DecidableEq, Repr

/-- Receipt does not require continued contact, consent to publication, or
employment. Those questions are separate under Standing. -/
def receive (n : Notice) (owner reviewer escalation : Office) : Work :=
  ⟨n, reviewer, escalation, owner, false⟩

/-- Only an accepted handoff changes the reviewer; it does not close the work. -/
def transfer (w : Work) (next : Office) (accepted : Bool) : Work :=
  if accepted && next != w.dutyOwner then { w with reviewer := next } else w

def needsEscalation (w : Work) (now : Tick) : Prop :=
  w.resolved = false ∧ w.notice.usefulUntil ≤ now

/-- A material unresolved objection stays the proposed high-risk act. Receiving
an allegation does not settle its truth or determine its materiality. -/
def mayProceed (w : Work) (material noRetaliation independentAnswer : Prop) : Prop :=
  w.reviewer ≠ w.dutyOwner ∧ noRetaliation ∧ independentAnswer ∧ (material → w.resolved = true)

theorem received_notice_is_open (n : Notice) (owner reviewer escalation : Office) :
    (receive n owner reviewer escalation).resolved = false := rfl

theorem transfer_preserves_notice (w : Work) (next : Office) (accepted : Bool) :
    (transfer w next accepted).notice = w.notice ∧
    (transfer w next accepted).resolved = w.resolved ∧
    (transfer w next accepted).dutyOwner = w.dutyOwner ∧
    (transfer w next accepted).escalation = w.escalation := by
  unfold transfer
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem refused_transfer_retains_work (w : Work) (next : Office) :
    transfer w next false = w := by simp [transfer]

theorem payer_cannot_be_assigned_reviewer (w : Work) :
    transfer w w.dutyOwner true = w := by simp [transfer]

theorem overdue_open_notice_escalates (w : Work) (now : Tick)
    (openWork : w.resolved = false) (late : w.notice.usefulUntil ≤ now) :
    needsEscalation w now := ⟨openWork, late⟩

theorem pending_material_notice_stays (w : Work) (material noRetaliation answer : Prop)
    (isMaterial : material) (openWork : w.resolved = false) :
    ¬ mayProceed w material noRetaliation answer := by
  intro eligible
  have impossible := openWork.symm.trans (eligible.2.2.2 isMaterial)
  contradiction

theorem retaliation_blocks (w : Work) (material noRetaliation answer : Prop)
    (retaliation : ¬ noRetaliation) : ¬ mayProceed w material noRetaliation answer := by
  intro h
  exact retaliation h.2.1

theorem conflicted_reviewer_blocks (w : Work) (material noRetaliation answer : Prop)
    (conflict : w.reviewer = w.dutyOwner) : ¬ mayProceed w material noRetaliation answer := by
  intro h
  exact h.1 conflict

#print axioms conflicted_reviewer_blocks
#print axioms received_notice_is_open
#print axioms transfer_preserves_notice
#print axioms refused_transfer_retains_work
#print axioms payer_cannot_be_assigned_reviewer
#print axioms overdue_open_notice_escalates
#print axioms pending_material_notice_stays
#print axioms retaliation_blocks

end AnswerableCare.SafetyNotice
