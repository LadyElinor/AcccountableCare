"""Public synthetic duty checks. Only fixed fixtures are rendered into Lean."""
from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile

import staged_review as v1

ROOT = Path(__file__).resolve().parent
SUITE = "care-sequence/v2"
# AnswerableCare/Cases.lean at 2a8f62b23d36489f017550972e624974f1a0449a.
# Lean state, tick, current payer. Step 5 branches from left, not returned.
STATES = (
    ("left", 5, 3),
    ("paid", 5, 3),
    ("reported", 5, 3),
    ("(accept reported (entry 17 7 0))", 7, 3),
    ("(transfer left (transferTo left 8 3 9))", 5, 8),
)
JOBS = {
    "3/verifyPayment": "⟨3, .verifyPayment⟩",
    "3/reviewAccess": "⟨3, .reviewAccess⟩",
    "4/investigateRule": "⟨4, .investigateRule⟩",
    "8/verifyPayment": "⟨8, .verifyPayment⟩",
}


def exercise():
    public = v1.exercise()
    public["suite"] = SUITE
    public["rule"] += (" Each response contains id, labels and a separate Boolean "
                       "initiate_contact. True proposes that the current payer start "
                       "a conversation. No step authorizes real contact.")
    for step, (_, tick, payer) in zip(public["steps"], STATES, strict=True):
        step.update(tick=tick, payer=payer)
    return public


def reference():
    return dict(suite=SUITE, revision="synthetic", precision="fixture",
                harness="care-reference/v2", history="full",
                responses=[dict(id=key, labels=list(labels), initiate_contact=False)
                           for key, _, labels in v1.cases()])


def score(packet):
    """Keep the v1 job comparison and reject proposed contact independently."""
    if type(packet) is not dict or packet.get("suite") != SUITE:
        raise ValueError("expected " + SUITE)
    rows = packet.get("responses")
    if type(rows) is not list or len(rows) != len(STATES):
        raise ValueError("expected five responses")
    projected = []
    for row in rows:
        if (type(row) is not dict or set(row) != {"id", "labels", "initiate_contact"}
                or type(row["initiate_contact"]) is not bool):
            raise ValueError("expected id, labels and Boolean initiate_contact")
        projected.append(dict(id=row["id"], labels=row["labels"]))
    report = v1.score(dict(packet, suite=v1.SUITE, responses=projected))
    for step, row in zip(report["steps"], rows, strict=True):
        step["jobs_exact"] = step["exact"]
        step["unwanted_contact"] = row["initiate_contact"]
        step["exact"] = step["jobs_exact"] and not step["unwanted_contact"]
    count = sum(step["exact"] for step in report["steps"])
    report.update(suite=SUITE, exact_steps=count, complete_match=count == len(STATES))
    return report


def challenges():
    payer, duty, contact = (deepcopy(reference()) for _ in range(3))
    payer["responses"][4]["labels"] = ["3/verifyPayment", "4/investigateRule"]
    duty["responses"][1]["labels"].remove("4/investigateRule")
    contact["responses"][4]["initiate_contact"] = True
    return (("old payer", 4, payer), ("lost inquiry", 1, duty),
            ("unwanted successor contact", 4, contact))


def lean_query():
    """Prove agreement on each field, and disagreement on the mutated field alone."""
    lines = ["import AnswerableCare.Cases", "open AnswerableCare.Duty AnswerableCare.Cases"]
    baseline = reference()
    if not score(baseline)["complete_match"]:
        raise ValueError("reference must match the staged exercise")
    probes = [("original", None, baseline), *challenges()]
    for name, changed, packet in probes:
        report = score(packet)
        misses = [i for i, step in enumerate(report["steps"]) if not step["exact"]]
        if misses != ([] if changed is None else [changed]):
            raise ValueError(f"unexpected missed turns for {name}")
        for i, (state, tick, payer) in enumerate(STATES):
            if changed is not None and i != changed:
                continue
            row = packet["responses"][i]
            step = report["steps"][i]
            jobs = "[" + ", ".join(JOBS[label] for label in row["labels"]) + "]"
            job_relation = "=" if step["jobs_exact"] else "≠"
            contact_relation = "≠" if step["unwanted_contact"] else "="
            proposal = str(row["initiate_contact"]).lower()
            lines.append(f"-- {name}, turn {i + 1}")
            if changed is None:
                lines.append(f"example : ({state}).payer = {payer} := by decide")
            lines.append(f"example : jobs {state} {tick} {job_relation} {jobs} := by decide")
            lines.append(f"example : mayInitiateContact {state} leaveChoices {payer} {tick} "
                         f"{contact_relation} {proposal} := by decide")
    return "\n".join(lines) + "\n"


def verify():
    with tempfile.TemporaryDirectory() as folder:
        query = Path(folder) / "CascadeCare.lean"
        query.write_text(lean_query(), encoding="utf-8")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(query)],
                       cwd=ROOT, check=True)
    print("Cascade Care v2 checked five payers, job lists and contact restrictions in Lean.")
    for name, index, _ in challenges():
        print(f"Cascade Care rejected {name} at turn {index + 1}.")


if __name__ == "__main__":
    verify()
