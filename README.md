# Answerable Care in Lean 4

**Version 0.4.0 · Lean 4.19.0**

What does an office still owe after the person who reported harm goes home? If the receiving register says that a payment arrived, the office can establish the amount credited. The person alone can volunteer an account of what that payment meant to them. An access problem, an unpaid balance and a defect in the underlying rule each have their own follow-up.

## Before an award, check what the office measured

Two applicants have no recorded visits. One had no need for the service. The other could never reach it. Giving equal treatment to equal assessments leaves a question open. How did the office establish need?

[The intake example](AnswerableCare/Intake.lean) adds an optional first step to `Standing.basicCareResponse`. On a request for help, use `Intake.respond` with the person, case and revision of the request. Past spending and visits may prompt questions. Changing either leaves the response unchanged with the same individual finding. Missing, disputed, future, expired or mismatched findings route the request to office review. The last day of validity is included. The two applicants can receive different responses on current evidence. A finding of ineligibility still calls for reasons and an appeal.

**Office procedure.** Ask privately about barriers to access. Record the basis of the finding and give the applicant a way to correct its interpretation outside the originating office. Assign a reviewer and protect the earliest useful deadline, urgent help and existing entitlements. Recheck disputed decisions that used the same assumption. Never demand a new assessment as a condition for paying an established award.

Lean can check the supplied scope, dates and dispute flag. It cannot tell whether an assessor silently reused the same proxy or an applicant could reach the reviewer. Test that separately by reviewing cases of zero use with people who tried to obtain service. The example takes its motivation from [Obermeyer and colleagues on spending and illness](https://pubmed.ncbi.nlm.nih.gov/31649194/). It makes no clinical or eligibility finding.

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
