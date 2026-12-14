"""Check observable policy outcomes after deliberately weakening one rule at a time."""
from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verify import ROOT, check_lean, table


@dataclass(frozen=True)
class Mutation:
    name: str
    module: str
    original: str
    weakened: str
    policy_holds: str  # Closed Lean expression of type Bool, evaluated by the kernel.


MUTATIONS = (
    Mutation("Zero use alone cannot justify refusal", "Intake",
             "| none => .needsReview",
             "| none => if f.pastVisits == some 0 then .ineligible else .needsReview",
             "Intake.respond ⟨7,42,2⟩ 6 ⟨false,false,false,true⟩ ⟨some 0,some 0,none,false⟩ == .reviewWithOffice"),
    Mutation("An earlier assessment cannot decide a revised request", "Intake",
             "r.request == q && ", "",
             """let f : Intake.File := ⟨none,none,some ⟨⟨7,42,1⟩,4,6,.ineligible⟩,false⟩
                Intake.assessedNeed ⟨7,42,2⟩ 6 f == .needsReview"""),
    Mutation("A disputed assessment requires review", "Intake",
             " && !f.disputed", "",
             """let q : Intake.Request := ⟨7,42,2⟩
                let f : Intake.File := ⟨none,none,some ⟨q,4,6,.ineligible⟩,true⟩
                Intake.assessedNeed q 6 f == .needsReview"""),
    Mutation("A signature cannot override a penalty for declining", "Standing",
             " && preservesOwedHelp c.terms", "",
             """let c := {contact 42 1 10 with terms := .owed ⟨true,false⟩}
                !(permits [c] c.scope 3)"""),
    Mutation("A grant cannot carry over to a different case", "Duty",
             "⟨s.award.person,office,.conversation,s.award.caseId⟩",
             "⟨s.award.person,office,.conversation,42⟩",
             """let other := {initial with award := {award with caseId := 43}}
                !(mayInitiateContact other [contact 42 1 10] 3 2)"""),
    Mutation("Returning requires fresh permission for contact", "Duty",
             "s.contactSince ≤ c.atTime && freelyAgreed c", "freelyAgreed c",
             """let back := resumeParticipation left ⟨42,7,6⟩
                !(mayInitiateContact back [contact 42 1 10] 3 7)"""),
    Mutation("A disputed balance cannot be selected by arrival order", "Ledger",
             "| _ => return .disputed",
             "| _ => return (group.head?.map (fun e => Status.agreed e.value)).getD .disputed",
             "delivery conflicting == .disputed"),
    Mutation("New conflicting evidence reopens an incomplete adjudication", "Ledger",
             "xs.all (fun x => decide (x ∈ ys)) && ys.all", "ys.all",
             """let settled := reconcileBalance conflicting (balanceOrder [zero,full] 100)
                delivery (accept settled (entry 16 4 40)) == .disputed"""),
    Mutation("A handoff cannot put the reviewer in charge of payment", "Duty",
             "t.recipient != s.inquiryOwner && ", "",
             "(transfer paid (transferTo paid 4 7 9)).payer == paid.payer"),
    Mutation("A closed search cannot clear a named correction", "Duty",
             "| .correction id, _ => some ⟨s.inquiryOwner,.followCorrection id⟩",
             "| .correction id, _ => if findingStatus s .search == .agreed .noFurtherCases then none else some ⟨s.inquiryOwner,.followCorrection id⟩",
             """let outstanding := check (.correction 91) 11 4 .correctionOutstanding
                (jobs (reviewRule (reviewRule paid outstanding) searchComplete) 7).contains ⟨4,.followCorrection 91⟩"""),
    Mutation("An unread account still has an owner after closure", "Duty",
             "a.assessment == .other && !s.readings.any", "a.assessment == .difficulty && !s.readings.any",
             "(jobs (hear closed otherReport) 7).contains ⟨4,.readAccount 32⟩"),
    Mutation("A review is due at the deadline itself", "Duty",
             "s.nextReview ≤ now && !pending.isEmpty", "s.nextReview < now && !pending.isEmpty",
             "(jobs initial 10).contains ⟨5,.escalateReview⟩"),
    Mutation("A publication cannot correct itself", "PublicRecord",
             "c.eventId != p.eventId && ", "",
             """let p : Publication := ⟨1,6,7,2,1,"Payment arrived."⟩
                let c : CorrectionNotice := ⟨1,1,6,p.assertion,.retract,"Payment was returned.",2,2,false,[⟨1,7,3⟩]⟩
                !(repairs c p)"""),
    Mutation("A failed rights screen blocks an otherwise authorized plan", "Judgment",
             "passesScreen p.proposal.plan && ", "",
             """let p : Proposal := ⟨42,1,.authorize,⟨true,0,[],true⟩⟩
                let e : Evidence := {proposal := p,hazard := some 1,interventionFit := some 2}
                !(mayProceed ⟨3,p,1⟩ e ⟨p,true,true⟩ (some ⟨3,p,0,5,none⟩))"""),
    Mutation("Relaying the original source cannot verify a destination", "CareUnderPressure",
             " && !known.any (·.root == r.root)", "",
             """let selfReport := PressureCases.confirmation PressureCases.direction 11 1 1 7
                let book := PressureCases.file.record selfReport
                let forwarded := {PressureCases.appeal with presenter := 24}
                PressureCases.stepOf (PressureCases.examine PressureCases.owing book 2 forwarded) == some .checkRoute"""),
    Mutation("Waiting cannot erase an unresolved route objection", "CareUnderPressure",
             "r.filed ≤ now && r.statement == .challenge key",
             "r.filed ≤ now && now ≤ r.filed + 1 && r.statement == .challenge key",
             """let book := PressureCases.contested
                CareUnderPressure.routeStatus book PressureCases.direction 4 == .challenged"""),
    Mutation("A tip from an unverified source needs independent review before it can block payment", "CareUnderPressure",
             "| .open => directory.any (·.covers r)", "| .open => true",
             """let tip := {PressureCases.objection with root := 77, channel := 177}
                let book := (PressureCases.file.record PressureCases.verified).record tip
                PressureCases.stepOf (PressureCases.examine PressureCases.owing book 2) == some .readyForApproval"""),
    Mutation("The earlier screen cannot use tomorrow's receiving record", "CareUnderPressure",
             "receipts := s.receipts.filter (·.tick ≤ now)", "receipts := s.receipts",
             """let s := PressureCases.credit PressureCases.owing 8 16 100
                let book := PressureCases.file.record PressureCases.verified
                PressureCases.stepOf (PressureCases.examine s book 2) == some .readyForApproval"""),
    Mutation("Excess credit requires reconciliation", "CareUnderPressure",
             "received > s.award.amount then .reconcileExcess", "received > s.award.amount then .exactCredit",
             """let s := PressureCases.credit PressureCases.owing 1 16 110
                PressureCases.stepOf (PressureCases.examine s PressureCases.file 2) == some .reconcileExcess"""),
    Mutation("A payment nomination retains an approval task", "CareUnderPressure",
             "| .submit j => [.seekApproval j]", "| .submit _ => []",
             """let book := PressureCases.file.record PressureCases.verified
                let result := PressureCases.examine PressureCases.owing book 2
                PressureCases.assigned result 3 (.seekApproval PressureCases.direction) (.byTime 3)"""),
    Mutation("The standing case deadline bounds the next review", "CareUnderPressure",
             "min s.nextReview w.lastUseful ≤ w.nextCompletion", "w.lastUseful ≤ w.nextCompletion",
             "CareUnderPressure.schedule PressureCases.owing ⟨5,8,10⟩ == .escalateNow 5"),
    Mutation("Evidence and reasons must name the nominated instruction", "CareUnderPressure",
             " && g.instruction == grounds.instruction", "",
             """let book := PressureCases.file.record PressureCases.verified
                let grounds := PressureCases.grounds PressureCases.alternate
                let grant := some (PressureCases.mandate PressureCases.direction)
                !(CareUnderPressure.mayApprove PressureCases.owing 3 PressureCases.appeal book (PressureCases.window 2) none grounds grant)"""),
    Mutation("Omitting a verified destination cannot turn the other into a sole candidate", "CareUnderPressure",
             "nominate (eligibleInstructions s f w.now)",
             "nominate ((eligibleInstructions s f w.now).filter (fun j => j == i || alternative == some j))",
             """let book := (PressureCases.file.record PressureCases.verified).record PressureCases.otherVerified
                let result := PressureCases.examine PressureCases.owing book 2
                PressureCases.nominationOf result == some (.chooseOne [PressureCases.direction,PressureCases.alternate])"""),
    Mutation("A selection cannot depend on confirmation filed after the choice", "CareUnderPressure",
             "choice.supportedAtDecision s f", "true",
             """let d := PressureCases.direction
                let alt := PressureCases.alternate
                let late := PressureCases.confirmation alt 18 1 3 7
                let book := (PressureCases.file.record PressureCases.verified).record late
                let choice : CareUnderPressure.Selection := ⟨[(d,PressureCases.verified),(alt,late)],alt,1,91⟩
                let grant := some {(PressureCases.mandate alt) with selection := some choice}
                !(CareUnderPressure.mayApprove PressureCases.owing 3 PressureCases.appeal book (PressureCases.window 3) none (PressureCases.grounds alt) grant)"""),
)

CORE = ("Ledger", "Standing", "Intake", "Duty", "Judgment", "Practice", "PublicRecord", "Cases")
ORDER = (*CORE, "CareUnderPressure", "PressureCases")
COMMAND = re.compile(
    r"^(?:@\[[^\n]*?\]\s+)?(?:private\s+)?"
    r"(theorem|def|structure|inductive|abbrev|instance|namespace|end|open)\b"
)


def definitions(module):
    """Keep production definitions and fixtures. Exclude proofs that intentionally break in a mutant."""
    source = (ROOT / "AnswerableCare" / f"{module}.lean").read_text(encoding="utf-8")
    source = re.sub(r"/\-.*?\-/", "", source, flags=re.DOTALL)
    output = []
    omit = False
    for line in source.splitlines():
        if line.startswith("import "):
            continue
        command = COMMAND.match(line)
        if command:
            omit = command.group(1) == "theorem"
        if not omit:
            output.append(line)
    return "\n".join(output)


def check_outcomes(path, modules, expectations):
    required = ORDER if any(spec.module == "CareUnderPressure" for _, spec, _ in expectations) else CORE
    lines = ["import Std", *(modules[name] for name in required), "namespace AnswerableCare.Regression",
             "open Standing Duty Judgment PublicRecord Cases"]
    for number, spec, expected in expectations:
        # Align successive lets as required by Lean's layout rules.
        body = "\n".join("  " + line.strip() for line in spec.policy_holds.splitlines())
        lines.append(f"def probe{number} : Bool :=\n{body}")
        lines.append(f"example : probe{number} = {expected} := by decide")
    lines.append("end AnswerableCare.Regression")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(f"Could not verify the expected outcome in {path.name}.\n{run.stdout}{run.stderr}")


def check_source_swap(first, second, same_proposition=False):
    ids = {first, second}
    obligations = [r for r in table("obligations.tsv") if r["id"] in ids]
    claims = {r["id"]: r for r in table("principles.tsv") if r["id"] in ids}
    check_lean(set(), set(), obligations, claims.values())
    claims[first]["lean"], claims[second]["lean"] = claims[second]["lean"], claims[first]["lean"]
    try:
        check_lean(set(), set(), obligations, claims.values())
    except RuntimeError as error:
        names = [r["lean"].split(";")[0] for r in claims.values()]
        if not same_proposition and str(error).count("type mismatch") >= 2 and all(name in str(error) for name in names):
            return
        raise
    except ValueError as error:
        if same_proposition and str(error).startswith("Changed reviewed citation") and all(i in str(error) for i in ids):
            return
        raise
    raise RuntimeError("The two different source obligations accepted each other's proof.")


def check_unfinished_proof():
    """The normal Lake build must reject a private theorem outside the public inventory."""
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name in ("lakefile.toml", "lean-toolchain"):
            shutil.copy(ROOT / name, root / name)
        module = root / "AnswerableCare.lean"
        module.write_text("private theorem complete : True := True.intro\n", encoding="utf-8")
        subprocess.run(["lake", "build"], cwd=root, check=True)
        module.write_text("private theorem complete : True := by sorry\n", encoding="utf-8")
        mutant = subprocess.run(["lake", "build"], cwd=root, text=True, capture_output=True)
        output = mutant.stdout + mutant.stderr
        if mutant.returncode == 0 or "declaration uses 'sorry'" not in output:
            raise RuntimeError("Expected the normal Care build to reject an unfinished proof.\n" + output)
        print("Detected an unfinished private proof in the normal build.")


def main():
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    modules = {name: definitions(name) for name in ORDER}
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        check_outcomes(tmp / "Baseline.lean", modules,
                       [(i, spec, "true") for i, spec in enumerate(MUTATIONS)])
        for i, spec in enumerate(MUTATIONS):
            module = modules[spec.module]
            if module.count(spec.original) != 1:
                raise ValueError(f"{spec.name}: expected exactly one target in {spec.module}")
            changed = {**modules, spec.module: module.replace(spec.original, spec.weakened)}
            check_outcomes(tmp / f"Mutant{i}.lean", changed, [(i, spec, "false")])
            print(f"Detected: {spec.name}", flush=True)
    check_source_swap("P19", "P20")
    check_source_swap("P10", "P24", same_proposition=True)
    check_unfinished_proof()
    print(f"Verified {len(MUTATIONS)} executable regressions and two swapped pairs of source links.")


if __name__ == "__main__":
    main()
