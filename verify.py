"""Build Lean, reconcile the corpus inventories, and audit named declarations."""
import argparse
import csv
import json
import os
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "sources"
SYMBOL = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+")
THEOREM = re.compile(r"^(?:@\[[^\n]*?\]\s+)?theorem (\w+)", re.MULTILINE)
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def table(name):
    with (SOURCES / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def identical(label, actual, expected):
    if Counter(actual) != Counter(expected) or len(set(actual)) != len(actual):
        raise ValueError(f"{label}: duplicate, missing or unexpected source locator")


def check_lean(symbols, theorems, obligations, claims):
    lines = ["import AnswerableCare", "open AnswerableCare"]
    primary = {c["id"]: c["lean"].split(";")[0] for c in claims}
    for row in obligations:
        name = primary[row["id"]]
        if not SYMBOL.fullmatch(name):
            raise ValueError(f"Invalid primary theorem for {row['id']}: {name!r}")
        lines.append(f'example : ({row["expected_type"]}) := @AnswerableCare.{name}')
    for symbol in sorted(symbols):
        if not SYMBOL.fullmatch(symbol):
            raise ValueError(f"Invalid declaration name {symbol!r}")
        lines.append(f"#check AnswerableCare.{symbol}")
    lines.extend(f"#print axioms AnswerableCare.{name}" for name in sorted(theorems))
    with tempfile.TemporaryDirectory() as tmp:
        query = Path(tmp) / "References.lean"
        query.write_text("\n".join(lines) + "\n", encoding="utf-8")
        cmd = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(query)], cwd=ROOT,
                             capture_output=True, text=True)
    if cmd.returncode:
        raise RuntimeError(cmd.stdout + cmd.stderr)
    # Closed examples can reduce to the same proposition. Retain their actual
    # subjects by checking the reviewed citation independently of type conversion.
    mismatched = [r["id"] for r in obligations if primary[r["id"]] != r["reviewed_theorem"]]
    if mismatched:
        raise ValueError("Changed reviewed citation for " + ", ".join(mismatched))
    for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", cmd.stdout):
        unexpected = {item.strip() for item in block.split(",")} - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"Unexpected proof dependencies: {unexpected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bridges", nargs=2, metavar=("COMMONWEALTH_FORMAL", "BABALON_FORMAL"),
                        help="also check the two proofs against built project directories")
    parser.add_argument("--review", metavar="PACKET", help="review evidence and exit")
    args = parser.parse_args()
    if args.review is not None:
        if args.bridges is not None:
            parser.error("--review cannot replace bridge verification")
        from decision_review import read_review
        try:
            print(json.dumps(read_review(args.review), indent=2, sort_keys=True))
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
        return
    subprocess.run([sys.executable, "-m", "unittest", "discover", "-s", "tests"],
                   cwd=ROOT, check=True)

    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    from cascade_care import verify as verify_cascade_care
    verify_cascade_care()
    anchors = json.loads((SOURCES / "anchors.json").read_text())["sources"]
    claims, sayings, readings = [table(f"{name}.tsv") for name in ("principles", "proverbs", "readings")]
    expected = anchors["pearls"]["ids"] + [a["id"] for a in anchors["covenant"]["articles"]]
    identical("Pearls and articles", [c["id"] for c in claims], expected)
    numbered = [(f"{s['chapter']}.{s['saying']}", int(s["page"])) for s in sayings]
    identical("Numbered proverbs", numbered, [(s["id"], s["page"]) for s in anchors["proverbs"]["sayings"]])
    symbols = set()
    for row in claims:
        if row["status"] not in {"premise", "rule", "example", "partial"} or not row["scope"]:
            raise ValueError(f"Missing interpretation or invalid status for {row['id']}")
    for row in sayings:
        if row["status"] not in {"related", "open"} or bool(row["lean"]) != (row["status"] == "related"):
            raise ValueError(f"Inconsistent proverb coverage: {row}")
    for row in claims + readings + [s for s in sayings if s["status"] == "related"]:
        symbols.update(row["lean"].split(";"))
    theorems = set()
    for path in sorted((ROOT / "AnswerableCare").glob("*.lean")):
        content = path.read_text(encoding="utf-8")
        for name in THEOREM.findall(content):
            theorems.add(f"{path.stem}.{name}")
    obligations = table("obligations.tsv")
    identical("Reviewed proof contracts", [row["id"] for row in obligations], expected)
    check_lean(symbols, theorems, obligations, claims)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "examples/Care_Under_Pressure.lean"],
                   cwd=ROOT, check=True)
    print(f"{len(obligations)} primary source links match their reviewed theorems and stated proof types.")
    print(f"{len(theorems)} named core theorems checked; {len(symbols)} distinct source-linked Lean declarations.")
    print(f"{len(claims)} numbered principles/articles; {len(readings)} additional readings.")
    print(f"{len(sayings)} proverbs inventoried: {dict(Counter(s['status'] for s in sayings))}.")
    if args.bridges:
        paths = [(ROOT / ".lake/build/lib/lean").resolve()]
        for raw in args.bridges:
            path = (Path(raw).resolve() / ".lake/build/lib/lean")
            if not path.is_dir():
                parser.error(f"Build the Lean project in {raw} first.")
            paths.append(path)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "bridges/Projects.lean"], cwd=ROOT, env=env, check=True)
        print("Two cross-project theorems checked.")


if __name__ == "__main__":
    main()
