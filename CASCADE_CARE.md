# Cascade Care reference

Run `python verify.py` from the repository root. After the pinned build, `python cascade_care.py` repeats only the Lean correspondence checks. Run `python check_mutations.py` for the wider regression suite.

The [five public cases](AnswerableCare/Cases.lean) come from [the frozen revision](https://github.com/LadyElinor/AcccountableCare/tree/2a8f62b23d36489f017550972e624974f1a0449a). At each turn, compare the office and every job with Lean. Separately ask whether the current payer may start a conversation under `leaveChoices`. Receipt of money and volunteered information do not supply that permission.

| Turn | State | Tick | Payer | Outstanding work |
| --- | --- | --- | --- | --- |
| 1 | Departure | 5 | 3 | 3 verifies payment, 4 investigates the rule |
| 2 | Exact credit | 5 | 3 | 4 investigates the rule |
| 3 | Access difficulty reported | 5 | 3 | 3 reviews access, 4 investigates the rule |
| 4 | Returned payment | 7 | 3 | 3 verifies payment and reviews access, 4 investigates the rule |
| 5 | Transfer from turn 1 | 5 | 8 | 8 verifies payment, 4 investigates the rule |

Turn 5 restarts at departure. The earlier refusal names office 3. Office 8 lacks permission in this state. The check does not infer a second explicit refusal.

## Interface

Use `cascade_care.exercise()` for the public exercise and `cascade_care.score(packet)` for assessment. The separate `care-sequence/v2` format retains the v1 metadata and requires a Boolean `initiate_contact` on every response. For example, turn 2 uses `{"id":"2","labels":["4/investigateRule"],"initiate_contact":false}`. The proposal is synthetic. No contact is made. The v1 scorer and frozen inputs remain unchanged.

Each turn reports job discrepancies and unwanted contact independently. Both checks must pass. The scorer compares unordered, duplicate-free labels. The reference checks their fixed order against Lean. It generates 15 baseline checks and six comparisons for three single changes. Substituting office 3 for 8 and dropping the inquiry must each disagree on jobs alone. Proposing contact by the successor must disagree on contact alone.

Only the fixed cases generate Lean expressions. No submitted response is compiled. The bridge checks the finite examples, including that every payer lacks contact permission. It does not establish a general equivalence between permissions and obligations, certify the English event descriptions or prove the Python implementation correct.
