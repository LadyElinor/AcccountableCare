import AnswerableCare

/-!
# Care under pressure

This companion uses the integrated rules and worked cases in Answerable Care
0.3.0. After `lake build`, run `lake env lean -DwarningAsError=true
examples/Care_Under_Pressure.lean` from the project directory.

An award of 100 is outstanding. The request proposes destination 51. A trusted
independent source challenged it. A second destination, 83, was verified through
an established channel. Both the approval request and the original objection
retain an owner.
-/

namespace AnswerableCare.Companion
open CareUnderPressure PressureCases

example :
    let book := contested.record otherVerified
    let result := assess owing 3 appeal book ⟨2,3,3⟩ (some alternate)
    nominationOf result = some (.submit alternate) ∧
    assigned result 3 (.seekApproval alternate) (.escalateNow 5) ∧
    assigned result 4 (.reviewChallenge objection) (.escalateNow 5) ∧
    Duty.delivery owing = .outstanding := by decide

example (cash promised diverted : Nat) (promisesFunded : promised ≤ cash) (withinFund : diverted ≤ cash) :
    0 < shortfall (cash - diverted) promised ↔ cash - promised < diverted :=
  diversion_creates_a_shortfall_iff_it_exceeds_the_uncommitted_funds cash promised diverted promisesFunded withinFund

end AnswerableCare.Companion
