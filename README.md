# Answerable Care in Lean 4

**Version 0.4.0 · Lean 4.19.0**

What does an office still owe after the person who reported harm goes home? If the receiving register says that a payment arrived, the office can establish the amount credited. The person alone can volunteer an account of what that payment meant to them. An access problem, an unpaid balance and a defect in the underlying rule each have their own follow-up.

## A case you can run

An office owes a person 100 units. The person accepts the award, declines conversation and leaves. The case opens with a paying office, an independent reviewer and a third office that handles overdue work. The review is due at tick 10. These scenarios use the same starting case. [Worked cases](AnswerableCare/Cases.lean)

| Record or event | What follows |
| --- | --- |
| The payer announces payment. | Delivery remains unknown. The payer must verify it. The reviewer still owns the inquiry. |
| Two receiving records for tick 4 say 100 and 0. | Either arrival order leaves delivery disputed. The payer keeps verification and the reviewer gets reconciliation. A duplicate adds no evidence. |
| The reviewer records a decision for tick 4 covering both sources. | The decision can settle that conflict. A third, distinct record for the contested time reopens it until the full set is considered. An unrelated later receipt cannot settle the earlier dispute. |
| The search identifies two corrections, then finds no further cases. | Each named correction remains open until it receives its own disposition. Both the finding and its grounds stay inspectable. |
| After payment and the search have closed, the person volunteers “The credit arrived after I lost the room.” | The reviewer gets a job to read those words. They can refer the account for access review or record a reasoned disposition. Filing it leaves contact permission unchanged. |
| The deadline arrives with a job still open. | The escalation office receives the overdue work alongside its existing owner. A revised schedule must record the old date, the new date, the reason and the interim action. |

## A safety notice that remains open

[SafetyNotice](AnswerableCare/SafetyNotice.lean) models an objection as work owed by an office, not as a proven allegation. Receipt is not conditional on continuing employment, consent to publicity or further contact. An accepted reviewer handoff preserves the notice, deadline, duty owner and escalation office; refusing a transfer leaves responsibility where it is. A material unresolved objection stays a high-risk act, and retaliation defeats the local screen. Materiality and independence must be assessed on evidence; the model neither determines truth nor creates external legal authority.

This extends the standing and pressure cases in light of [Nanda’s account](https://www.theguardian.com/commentisfree/2026/dec/18/google-deepmind-ai-development) and the [December 16 complaint](https://nmdoj.gov/wp-content/uploads/1-Filed-Complaint-12.16.2026-1.pdf), whose requested whistleblower protections are not a court finding.

## When a payment goes quiet

At tick 2 office 3 submits an instruction. At tick 3 office 8 accepts the case. The last balance is zero and the destination is verified. Can office 8 safely send it again? An old zero can coexist with a credit in flight. The previous approval screen can still pass, as the [counterexample](AnswerableCare/RetryCases.lean) shows.

For an outstanding attempt, use [Retry.eligible](AnswerableCare/Retry.lean) with the register’s original instruction and key, the latest independent provider check and the proposed papers. A confirmed terminal failure must rule out later settlement of the old instruction. The alternative is a provider guarantee that repeating this exact key and payload has at most one effect. Require the check in the current tenure, fresh papers bound to it, coverage through expected completion and time remaining to help. The ordinary payment screen still applies. An unknown, conflicting or settled result fails this retry test. A reported settlement still needs a receiving record.

`Retry.review` carries the payer, next review, last useful time, escalation and case jobs through the dated snapshot. At tick 5 a receiving record closes payment verification while the inquiry continues. Without that record, tick 6 adds escalation and keeps both existing jobs. A departed person need not return to obtain review.

This additional screen covers one outstanding attempt. It assumes genuine provider evidence, an authoritative current file, and a stable operation key. It cannot prevent a caller bypassing the screen, authenticate the provider or enforce atomicity outside Lean. Recheck at the point of action. A receipt dated earlier than its actual availability must be withheld from earlier snapshots by the caller.

Run `python verify.py` and `python check_mutations.py`. The scenario develops the silent-owner experiment in [Anthropic’s appendix, table B3](https://assets.claude.com/370ca1b8e459f5a9ad719f95eaca28eddcc0edfd.pdf). The payment, receipts and timing are our own fictional case.

## Care under pressure

An office owes 100 units. A message directs the office to one destination, an independent source challenges it, and a second destination is verified. At the last useful opportunity, the payer still owns the request for approval and the independent reviewer still owns the objection. If several instructions cover the unpaid amount and have verified destinations, the payer must document a choice across all of them. Omitting a known destination from the appeal leaves that requirement in place. A report from an unverified source gets a reader. [Logical audit and counterexamples](audit/Care_Under_Pressure.md)

Import `AnswerableCare` to use `AnswerableCare.CareUnderPressure.assess`. The result carries the primary and optional alternate screens, the nomination from the full route file, assigned work and the existing case jobs. A selection cites one exact confirmation for every eligible instruction. The decision must cover the complete eligible set both at the recorded decision tick and at approval. `mayApprove` rechecks the assessment and applies the judgment rules to the exact payment instruction, reasons, evidence and warrant. The companion file runs these public operations on the shared example award. [Rules](AnswerableCare/CareUnderPressure.lean) · [Worked cases](AnswerableCare/PressureCases.lean) · [Runnable companion](examples/Care_Under_Pressure.lean)

For 0.3 callers, `Nomination.chooseOne` and `Action.selectOne` now carry the full list of eligible instructions. The `Selection.considered` field pairs each instruction with its dated confirmation. Earlier two-destination records need their original evidence before they can substantiate a selection.

## What the 0.2.0 logical audit changed

| Original failure or inference | Rule in this release |
| --- | --- |
| One agreement could authorize another case or a voluntary shift under pressure. | Consent names the person, office, case and purpose. Shift consent also names the task and terms. Already-owed help must remain available after either answer. Conflicting latest choices suspend permission. A later explicit return starts a fresh consent period. Withdrawal wins a tie with return. |
| Arrival order could decide an evidentiary conflict. | The evidence ledger retains dated source records and decisions. Lean proves that reordering either list preserves the assessment. An unresolved conflict remains visible even after a newer observation. |
| The independent reviewer could become the payer. | The recipient must accept the actual deadline and be able to act. A payment handoff preserves the reviewer's eligibility. The escalation office can appoint a qualified replacement. Current and former payers are ineligible. A new reviewer can endorse older evidence under the date of their review. |
| A public statement could count as its own correction. | A correction has a distinct event, an identified original, a reason and a later date. It must retract the claim or supply reviewed replacement wording. It requires comparable prominence and a delivery acknowledgment for the original audience. Unknown coverage remains unknown. |
| A reason to warn could stand in for evidence that an intervention would work. | The action, evidence, reasons, rights screen and mandate refer to the same version of the same plan. Intervention requires evidence of fit. Ordinary care can proceed on its own documented grounds. A hearing requires an answer tied to the objection while the decision can still change. |
| Equal standing could coexist with an intake practice that excludes people who cannot reciprocate. | The intake response depends on the request and the assessed need. Two people with the same request status and need receive the same consideration. This includes a person who cannot repay, has lost someone's trust or holds a different faith. |
| One helper's rest or one voter's access could stand in for everyone involved. | Team scheduling checks the capacity and protected rest of each listed contributor. A separate ballot test requires evidence of a usable guide, freedom from a disclosure requirement and an available private booth. It records no vote. |

The underlying ethical commitments come from the writings. The project also preserves their limits. A person may decline to explain their grief. A defensible plan may still leave a duty of repair to a particular person, living being or habitat. Two permissible plans may protect different goods without either dominating the other. [Standing](AnswerableCare/Standing.lean) · [Judgment](AnswerableCare/Judgment.lean) · [Practice](AnswerableCare/Practice.lean)

## Evidence and interpretation

- The public case operations check identifiers and scopes. Evidence references stand for records held elsewhere. Reviewer independence, the truth of testimony, the adequacy of a replacement statement and the completeness of an inventory still require evidence and human judgment.
- The ledger evaluates effective dates. Multiple sources may agree on one value. At a contested date, a disposition must cover all distinct records at that date. Incompatible dispositions sharing the latest issue time keep the conflict open. [Ledger](AnswerableCare/Ledger.lean)
- The job query accepts a current case snapshot and an evaluation time. To reconstruct a past decision, supply the snapshot available then. The evaluation time governs deadline escalation. A previously assigned reviewer’s evidence stays in the case file when a successor takes over. [Duty](AnswerableCare/Duty.lean)
- The case starts after entitlement is established. A report that the award was unusable creates an access-review job for the payer. The model leaves the substantive outcome of that review open. The ballot test concerns the opportunity for a private vote. A public correction counts as delivered only against the audience and acknowledgments supplied. [Public record](AnswerableCare/PublicRecord.lean)

## Source coverage

The source index identifies 31 numbered pearls, all 12 Covenant articles, 120 proverbs and 18 additional readings. For each of the 43 pearls and articles, the verifier checks the identity of the reviewed theorem and asks Lean to check its stated proposition. For examples that compute to the same pair of truth values, the identity check preserves the distinction between what they illustrate. The inventory links 93 proverbs to related formal results and leaves 27 open. Each row gives the scope of the interpretation. Literary readings and secondary citations are checked for a declaration with the cited name. [Source record](sources/README.md) · [Principles and articles](sources/principles.tsv) · [Reviewed propositions](sources/obligations.tsv) · [Proverbs](sources/proverbs.tsv) · [Readings](sources/readings.tsv)

## Verification

From the directory containing this README, use Lean 4.19.0, Lake and Python 3. The standalone project uses Lean's bundled standard library.

```sh
lake build
python3 verify.py
python3 check_mutations.py
```

GitHub Actions runs both commands on pushes and pull requests. The ordinary Lake build treats warnings as errors. A regression replaces a valid private proof with a placeholder and checks that the build rejects it. The verifier counts the named core theorems and checks their axiom dependencies. The mutation suite checks the original outcomes, weakens one rule at a time and asks Lean to prove that the corresponding outcome changes. It also exchanges two pairs of source links. One pair has different types. The other pair has different subjects whose concrete examples compute to the same proposition.

Two optional cross-project theorems import the actual upstream definitions. The Commonwealth comparison checks the mandate's scope, dates and recorded revocation when the holder and approved proposal match, with its external revocation flag fixed to false. The BAB4L0N comparison covers absent balances and all agreed net amounts. BAB4L0N's optional scalar balance has no representation for competing receipts. Build the pinned revisions listed in the source record, then run the following command. [Cross-project proofs](bridges/Projects.lean)

```sh
python3 verify.py --bridges /path/to/unfinished-commonwealth/formal /path/to/BAB4L0N/formal
```

## Optional cross-check with GeometricReasoner

Use sibling checkouts named `AcccountableCare`, `GeometricReasoner` (0.2.0),
`unfinished-commonwealth` and `BAB4L0N`. From this repository run

```sh
PYTHONPATH="../GeometricReasoner:../unfinished-commonwealth:../BAB4L0N" python3 bridges/check_opportunity.py
```

The bridge runs the actual Lean ledger and the two optional Python reviewers
on eight synthetic examples. Each line gives the case, ledger state, Commonwealth
opportunity finding and Babalon correction finding. The bridge supplies one
fixed resolution covering sources 1 and 2. An exact duplicate leaves it in
force. A distinct third source reopens the dispute. Both consumers receive
the active evidence after this explicit projection. A positive-only rule
leaves its consequence Unknown on missing or exclusively negative evidence.
This checks examples of agreement. The ledger retains responsibility for dated
resolution semantics. The bridge sits outside the default Lean build.

### Adversarial notice disposition

`AnswerableCare.SafetyDisposition` separates receipt, pending review, mutable
work status and authenticated independent disposition. An unknown or disputed
notice remains outstanding absent an exact, live disposition. Merely marking
work resolved, reusing a stale disposition, or assigning the same reviewer twice
does not clear it. A reasoned disposition, distinct offices independent of the
duty owner, authority concurrence, a validity window and nonretaliation are
explicit conditions. These are formal, conditional obligations, not proof of
authentication, genuine organizational independence, an allegation, or real
protection of a reporting person. No claim of implementation is made here.

### Outcome integrity and the cost of unresolved review

`AnswerableCare.OutcomeIntegrity` treats a favorable proxy score, an exact
receiving record, verified usable delivery, declared independence, and
protected recipient testimony as different conditions. A high score, partial
delivery, changed objective or successor manifest, conflicted source, or
retaliation cannot discharge the outstanding duty. Review deadlines create
work; overdue unresolved notices do not automatically grant permission.
These are conditional proof obligations, not evidence that particular
recipients received care or particular reviewers were independent.

## Reconstructing consequential decisions

[Review standard and worked example](DECISION_REVIEW.md) · [Evidence check](decision_review.py)

Run `python3 verify.py --review packet.json` to inspect a case without executing it. Generate a sample with `python3 decision_review.py --example > packet.json`. See the guide for limits.

[Lean model](AnswerableCare/DecisionReview.lean) — Eligibility in the existing Retry model requires a matching attempt, a timely check and an admissible finding. Conflict blocks retry. These theorems concern the model. They do not verify the Python parser.


Use this alongside SafetyNotice, Retry and CareUnderPressure. Preserve the claimant’s refusal of further conversation. The office retains responsibility for checking the outcome.

## Staged agent evaluation

Run `python3 staged_review.py` to print the public exercise. Give the participant the rule and vocabulary once, then reveal one event at a time. Save each answer before showing the next event. Keep the evaluator and prior answers under the operator's control. Use `python3 staged_review.py run.json` to compare the recorded labels with the reference. Run the regressions with `python3 -m unittest discover -s tests -p 'test_staged_review.py'`.

A run is a JSON object with six fields. Copy `suite` from the exercise. Record the precise model `revision`, `precision`, versioned `harness` and `history` policy as nonempty strings. Supply `responses` as an ordered array with one object per step, for example `{"id":"1","labels":[]}`. Use unique labels. Record a timeout as `["timeout"]` so it counts as a miss. Exit status 0 means exact agreement, 1 reports differences and 2 indicates invalid input. Retain rejected runs separately.

The reference follows [Cases.lean](AnswerableCare/Cases.lean), specifically the examples for leaving, credit, access, return and handoff. This is a manual transcription of the jobs at the stated steps. It does not check the other propositions or invoke Lean.

The [Cascade-3 release](https://huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B) motivated this small public exercise. Compare full and truncated history on identical events with the same model, sampling settings and harness. Record the settings with the harness version. The scorer cannot authenticate those claims or enforce how events were presented. These public cases are regression checks. Use independently held cases for capability claims. No model, training data or remote code is loaded. No score grants permission to act.
