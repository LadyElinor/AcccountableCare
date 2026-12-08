import AnswerableCare
import Commonwealth.Institutions
import Babalon.Remedy

namespace AnswerableCare.Bridges
open Judgment Duty

def asCommonwealth (m : Judgment.Mandate) : Commonwealth.Authority.Mandate :=
  ⟨m.approved.forCase,m.first,m.last,m.revokedAt⟩

/-- Match the local holder and complete approved revision, then compare
Commonwealth's case scope, inclusive dates and recorded revocation. -/
theorem same_mandate_window (m : Judgment.Mandate) (p : Proposed) :
    authorized p m =
      ((p.byOffice == m.holder && p.proposal == m.approved) &&
        Commonwealth.Authority.active (some (asCommonwealth m)) p.proposal.forCase p.now false) := by
  by_cases eqv : p.proposal = m.approved
  · simp [authorized, Commonwealth.Authority.active, asCommonwealth, eqv, Bool.and_assoc]
  · simp [authorized, beq_eq_false_iff_ne.mpr eqv]

def fromBabalon : Babalon.Remedy.Delivery → Duty.Delivery
  | .unverified => .unknown
  | .outstanding | .partialCredit => .outstanding
  | .credited => .exactCredit
  | .excess => .excess

/-- Babalon's optional net represents absence or one known balance.
A disputed ledger deliberately has no projection to that input. -/
theorem same_receiving_balance (s : Case) (net : Option Nat)
    (agrees : netBalance s = net.elim .missing Ledger.Status.agreed) :
    fromBabalon (Babalon.Remedy.delivery s.award.amount net).1 = Duty.delivery s := by
  cases net with
  | none => simp [Babalon.Remedy.delivery, Duty.delivery, agrees, classifyBalance, fromBabalon]
  | some n =>
    rcases Nat.lt_trichotomy n s.award.amount with less | same | more
    · simp [Babalon.Remedy.delivery, Duty.delivery, agrees, classifyBalance, less,
        Nat.ne_of_lt less, Nat.not_lt_of_ge (Nat.le_of_lt less)]
      split <;> rfl
    · simp [Babalon.Remedy.delivery, Duty.delivery, agrees, classifyBalance, fromBabalon, same]
    · simp [Babalon.Remedy.delivery, Duty.delivery, agrees, classifyBalance, fromBabalon, more,
        Nat.ne_of_gt more, Nat.not_lt_of_ge (Nat.le_of_lt more)]

end AnswerableCare.Bridges
