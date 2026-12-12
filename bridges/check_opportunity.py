"""Cross-check positive inferences in two sibling repositories against the Lean ledger."""

import json
import subprocess
from pathlib import Path

from babalon.remedy import review
from babalon.remedy_evidence import explain
from commonwealth.remediation_v1.opportunity import assess

ROOT = Path(__file__).resolve().parents[1]
COMMON = ROOT.parent / "unfinished-commonwealth/examples"
BAB = ROOT.parent / "BAB4L0N/tests/fixtures/commonwealth"
# Source 1 affirms, 2 and 3 oppose. Resolution 42 explicitly covers sources 1 and 2.
SCENARIOS = {
    "empty": [],
    "one": [1],
    "opposed": [1, 2],
    "reverse": [2, 1],
    "settled": [2, 1],
    "duplicate": [1, 2, 1],
    "reopened": [1, 2, 3],
    "negative": [2],
}


def compare(name, sources):
    packet = json.loads((COMMON / "deadline-packet.json").read_text())
    evidence = json.loads((COMMON / "deadline-evidence.json").read_text())
    packet["records"] = packet["records"][:1]
    evidence["accounts"] = []
    case = json.loads((BAB / "owed-assistance.json").read_text())
    findings = case["inquiry"]["findings"]
    template = findings.pop()
    findings.clear()
    # This adapter performs basis matching before invoking either consumer.
    active = list(dict.fromkeys(sources))
    if name in {"settled", "duplicate", "reopened"} and set(active) == {1, 2}:
        active = [42]
    for source in active:
        yes = source in (1, 42)
        key = "source-" + str(source)
        packet["records"].append(
            dict(
                id=key,
                at=9 if source == 42 else 8,
                source=key,
                kind="observation",
                text="Synthetic account",
            )
        )
        evidence["accounts"].append(
            dict(
                record=key,
                officer=evidence["officer"],
                at=8,
                kind="receipt" if yes else "no-receipt-through",
            )
        )
        findings.append(
            dict(
                template,
                record=key,
                at=8,
                result="correction-owed" if yes else "no-correction-found",
            )
        )
    warning = assess(packet, evidence, as_of=12)["opportunity"]
    file = explain(review(case, None, 12))["assessments"]["other-8"]
    return warning["finding"]["status"], file[0]["correction"]["finding"][
        "status"
    ] if file else "Unknown"


def main():
    subprocess.run(["lake", "build", "AnswerableCare.Ledger"], cwd=ROOT, check=True)
    lines = subprocess.check_output(
        ["lake", "env", "lean", "--run", "bridges/Opportunity.lean"],
        cwd=ROOT,
        text=True,
    )
    ledger = dict(row.split() for row in lines.splitlines())
    if ledger.keys() != SCENARIOS.keys():
        raise ValueError("Scenario mismatch")
    for name, rows in SCENARIOS.items():
        expected = {
            "missing": "Unknown",
            "negative": "Unknown",
            "positive": "Supported",
            "disputed": "Conditional",
        }[ledger[name]]
        actual = compare(name, rows)
        if actual != (expected, expected):
            raise ValueError((name, ledger[name], actual))
        print(name, ledger[name], *actual)


if __name__ == "__main__":
    main()
