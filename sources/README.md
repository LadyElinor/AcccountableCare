# Source record

The primary normative text is *The Covenant of Answerable Care*, v1.2, a proposed synthesis. Its twelve articles supply moral commitments. *What Judgment Asks of Us* supplies 31 numbered principles and examples. *The Commonplace* brings together 33 source works. Its third part prints all 120 sayings of *The Person at the Tap*. These are three different inventories. A principle repeated in the anthology is counted once.

The following source copies identify the versions consulted. For *The Commonplace*, the relevant selections are the opening inventory, chapters 1–9, the proverbs on pp. 46–62 and the source notes and bibliography on pp. 63–70. For *Wisdom in the Information Age*, the revised abstract supplies the separation of authority and corrigibility commitments. Its seven-plane revision adds purpose and strategy to the earlier five-plane account.

- `What_Judgment_Asks_of_Us.docx`, revision 0.
- `The_Commonplace.docx`, revision 1.
- `My_Share_of_the_Matter.docx`, revision 0.
- `What_Huda_Came_to_Say.docx`, revision 0.
- `Who_Set_the_Waiting_Period.md`, revision 0.
- `The_Covenant_of_Answerable_Care.md`, revision 2.
- `The_School_of_the_Open_Hand.docx`, revision null.
- `The_Freedom_to_Answer.docx`, revision 2.
- `Wisdom_in_the_Information_Age_Strategic_Network_Revision.tex`, revision null.
- `MYSTERIUM_Chapter_by_Chapter_Study_Guide.docx`, revision null.

The MYSTERIVM examples of Maria, Harper, Mary and Estrilda are attributed to the author’s episode account in the conversation. The revised chapter guide supplies its own prologue and rescue accounts. The two tellings differ in particulars, including what happens to the candle. The shift example uses only the shared question of finite service. Its hours are illustrative. The examples do not establish that a scene changed an audience's behavior or disclose what any actual person felt.

## Reading the inventory

- `anchors.json` records the numbered markers extracted from the three source documents, including article headings and printed proverb pages. The verifier reconciles the principle and proverb tables against this inventory.
- `principles.tsv` maps each pearl and article to a declaration and a scope note. **Premise** marks an adopted norm. **Rule** marks a consequence of a model definition. **Example** marks a concrete witness or counterexample. **Partial** marks a selected operational consequence of a wider principle. A case can test the consistency of a moral commitment without establishing that people ought to adopt it.
- `obligations.tsv` records the reviewed theorem and expected Lean proposition for all 31 pearls and 12 articles. The verifier checks the first citation in each row of `principles.tsv` against both. The identity check also catches substitutions between worked examples that reduce to the same truth values. A reader can inspect each proposition alongside the passage and its stated scope.
- `proverbs.tsv` contains one row per saying, using its original chapter and within-chapter number. **Related** means a Lean declaration captures a particular implication or analogy. **Open** means we give a reading and make no formal claim for that saying. The gap includes what to ask a friend when a quarrel is retold, hospitality after recusal, and when urgency calls for speaking sooner.
- `readings.tsv` locates 18 cross-project, literary and worked-case readings. The Care Under Pressure entry records an application of the author's discussion of empathy and fraud. Its checks use an illustrative award. References to *A Philosophy of Reality, Care and Responsibility*, *Nousophia*, *The Nine Stations* and the Atlas there use the readings in *The Commonplace*. The anthology’s 33-work bibliography is a route back to texts. It is not a claim of a line-by-line formalization of all 33.

## Existing Lean work

The bridge file imports the actual upstream declarations. The two proofs use the following revisions.

- [The Unfinished Commonwealth, Institutions.lean](https://github.com/LadyElinor/unfinished-commonwealth/blob/84c46cca1c34f7fe6ba9d3df2981c86d7bb465d1/formal/Commonwealth/Institutions.lean)
- [BAB4L0N, Remedy.lean](https://github.com/LadyElinor/BAB4L0N/blob/4160026289d7c320325e29cb3cd8d373a0c51872/formal/Babalon/Remedy.lean)
- [BAB4L0N, remedy case and interpretation](https://github.com/LadyElinor/BAB4L0N/blob/4160026289d7c320325e29cb3cd8d373a0c51872/docs/REMEDY_REVIEW.md)

The Commonwealth comparison checks the scope and time of an active mandate after matching the office and approved plan. The BAB4L0N comparison covers a missing receiving balance or an agreed net amount, including zero, partial, exact and excess credit. A disputed ledger has no corresponding scalar input in BAB4L0N.

The method adapts Lexifina’s distinction between checking a reference, encoding a provision and rereading its language. Here the inventories check coverage, the primary proof statements make the readings inspectable, and executable counterexamples test the rules. The source documents retain authority over their own wording. [Alan Yahya, “Formally detecting logical errors in US law”](https://lexifina.com/blog/logical-errors-in-us-law)
