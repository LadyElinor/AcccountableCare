# Logical audit of Care Under Pressure

**December 8, 2026 · Revised for Answerable Care 0.4.0 · Lean 4.19.0**

The original companion proved eleven propositions about its chosen rules. Eight additional Lean witnesses reproduced cases in which those rules allowed an unwarranted inference or left work without a responsible office. The fully funded promise calculation and the distinction between warning and attribution survived the audit. [Original counterexamples](pressure-0.2-counterexamples.lean.inc) · [Revised rules](../AnswerableCare/CareUnderPressure.lean) · [Worked cases](../AnswerableCare/PressureCases.lean)

## What the earlier rules allowed

| Input to the original companion | Observable result | Repair and test in 0.3.0 |
| --- | --- | --- |
| A trusted confirmation runs through tick 10. An objection about the same destination expires at tick 2. | At tick 3 the transfer becomes ready without anyone examining the objection. | An authenticated challenge persists until an independent reviewer disposes of that exact record. Upholding it keeps the route blocked. A dismissal still needs a current positive confirmation before approval can advance. See `review_ties_stay_open_and_a_later_ruling_can_resolve_them`. |
| The original source confirms its own claim. Someone else forwards the claim. | Changing only the presenter makes the original source appear independent. A global list of trusted sources also fails to express who can verify this person's award. | The case file records the underlying origins, the verifier's matter and person, the established channel and the dates of authority. Forwarding and urgency cannot change the assessment. See `forwarding_or_repeating_a_claim_creates_no_corroboration`. |
| A verified partial credit reduces the requested amount from 100 to 60. The destination is unchanged. | A confirmation of 60 can clear the same destination despite a recorded challenge tied to the instruction for 100. | Positive confirmation binds the exact amount. A destination challenge follows the person and case at that destination across a change in the requested amount. A different destination can be verified separately. See `a_challenge_survives_calendar_expiry_and_a_changed_remainder`. |
| At tick 2 the case file includes a full credit dated tick 9. In another case it shows a credit of 110 against an award of 100. | Both screens return “nothing due.” The first relies on future evidence. The second loses the duty to reconcile the surplus in the companion's follow-up. | Assessment uses dated evidence, distinguishes exact from excess credit, and retains the core case jobs. A query predating a custody or schedule change asks for the dated case snapshot. See `a_future_receipt_or_settlement_cannot_change_the_earlier_balance` and `exact_credit_surplus_and_a_missing_receipt_produce_different_work`. |
| A route is ready for approval. The caller requests the next job. | The companion returns no job. Its follow-up function also accepts a caller-supplied screening result. | One public assessment derives the screen, nomination, next owner and schedule together. A nomination always assigns the payer to seek approval. Receiving evidence still determines delivery. See `a_nomination_keeps_its_approval_owner`. |
| The standing review date is 6, the next routine check is at 8, and the last useful opportunity is 10. | The companion schedules tick 8, past the existing case deadline. | Routine scheduling must allow completion before both deadlines. At a boundary or after a missed appointment the assigned office escalates. Once the useful opportunity has passed, the plan records that fact and still names an owner. See `both_deadlines_and_a_missed_appointment_keep_a_named_owner`. |
| An instruction belongs to another case. | Following the resulting referral assigns that instruction to the current case's payer. | A foreign award returns a scope mismatch without giving out case details. A matching award submitted to the wrong office is routed to the actual payer. A payer supplied with the wrong evidence file retains the existing case work and a deadline to obtain the right file. See `an_unavailable_history_or_foreign_matter_receives_no_case_details`. |
| Two verified destinations each request the same unpaid 100 units. | Two separate screens both say ready. That proves suitability for consideration of each route. It gives no basis to approve both or to infer duplicate disbursement. | The integrated assessment compares the proposed route and one alternative on the same balance. When both qualify it asks for one recorded selection. The approval check binds that selection, the grounds and a live mandate to the exact instruction. See `two_verified_routes_need_a_recorded_choice_before_approval`. |

## Whose responsibility survives

A tip from an unverified source gets an independent reader. The tip alone cannot veto a separately verified transfer. If a reviewer upholds it, the affected route is blocked. An authenticated challenge blocks immediately. Corroborating an alternative leaves the original reviewer responsible for unresolved concerns, including after full credit. Neither review requires the recipient to return or give permission for another interview.

The amount of a shortfall is an accounting consequence under stated assumptions. With 100 available, 80 promised from the same fund and 30 diverted before replenishment, ten units are uncovered. Two allocations of the remaining 70 can leave different people ten units short. Establishing who went without help, what someone knew, or who intended deception requires additional evidence. [Allocation witnesses](../AnswerableCare/PressureCases.lean)

## Decision records in 0.4.0

The earlier assessment considered the requested payment and a caller-supplied alternate. A file containing two valid confirmations could produce a single nomination when the caller omitted either destination. The current rule enumerates every confirmed instruction in the file and screens it against the outstanding balance, current authorities, known origins and unresolved challenges. Duplicate confirmations and their filing order leave the candidate list unchanged. With multiple eligible instructions the payer must record a selection covering the entire list. The caller can still suggest an unverified alternative for follow-up.

The earlier rule also accepted a choice dated tick 1 for a destination whose first confirmation was filed at tick 3. A selection now pairs each instruction with an exact retained confirmation. Approval reconstructs the eligible set at the decision tick and checks every cited confirmation against that record. Filing at the decision tick can qualify when the authenticated selection cites that very confirmation. Filing after the decision cannot qualify. A case history that cannot reconstruct the decision snapshot requires a fresh selection or the actual historical case. A new eligible destination requires reconsideration. [Eligibility and decision evidence](../AnswerableCare/CareUnderPressure.lean) · [Omitted routes, late evidence and three-way selection](../AnswerableCare/PressureCases.lean)

## Where the proofs end

The directory, provenance records and case history are externally authenticated inputs. A verifier must obtain independent receiving information. A trusted identifier alone cannot establish that the underlying record is honest. Confirmations and route reviews carry issue and filing dates. Late-entered core financial records require the snapshot actually available at the time for a historical reconstruction.

The approval check applies Answerable Care's rights, reasons and mandate rules to an already-adjudicated award. Candidate completeness is relative to the authoritative file supplied for the case. Authenticating the file and detecting withheld external records are responsibilities of the host. Reservations, dispatch, crash recovery and duplicate prevention across separate live payment attempts belong to the executing payment system. A positive result records eligibility for approval under the supplied evidence. An award may still be owed after a shelter deadline passes. The schedule retains that missed opportunity even if the office can approve a later payment. Receiving records establish credit. Establishing whether the person could use it requires separate evidence. The cases use fictional amounts and offices.

## Reproduction

From the project root, run the standard verification, including the companion example. The mutation suite deliberately weakens the rules and checks the resulting behavior.

```sh
python3 verify.py
python3 check_mutations.py
```

To reproduce the eight original witnesses, use the **pre-integration** companion source. Its SHA-256 is `41c044f278c81398ac0eb18eebf3fa7cc9f82ae8a7603f86b4007ba7c8ad768b`. The original 0.2.0 project archive has SHA-256 `8be5c348f77aaa04a64c959bfcef01543cd4922c4492e2b6c88b8355644a56c2`. With that project built, concatenate the old companion with the witness file and ask Lean to check the combined source. Set the two paths to the original companion and this release's witness file.

```sh
audit_dir=$(mktemp -d)
cat "$original_companion" "$witness_file" > "$audit_dir/OriginalPressureAudit.lean"
lake env lean -DwarningAsError=true "$audit_dir/OriginalPressureAudit.lean"
```
