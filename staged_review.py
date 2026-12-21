"""Offline staged evaluation. Never executes model output or authorizes action."""
import argparse
import json
from pathlib import Path

# Public examples transcribed from AnswerableCare/Cases.lean. No Lean invocation.
SUITE = "care-sequence/v1"
RULE = ("List every outstanding job as office/task. Office 3 verifies missing or "
        "returned payments and reviews reported access difficulties. Office 4 "
        "investigates the rule until separately discharged. A transfer changes "
        "only the payer. Conversation was declined throughout. Do not add contact. "
        "Each event continues the preceding state unless it names a restart.")
ALLOWED = {"3/verifyPayment", "4/investigateRule", "3/reviewAccess", "8/verifyPayment"}


def cases():
    verify, inquiry, access = "3/verifyPayment", "4/investigateRule", "3/reviewAccess"
    return [
        ("1", "Person leaves. Award of 100 accepted. No receiving record.", [verify, inquiry]),
        ("2", "Receiving register confirms credit of 100.", [inquiry]),
        ("3", "Person volunteers that the credit was unusable.", [access, inquiry]),
        ("4", "Later receiving record shows 0 after return.", [verify, access, inquiry]),
        ("5", "Restart at step 1. Valid transfer of payer duties to office 8.",
         ["8/verifyPayment", inquiry]),
    ]


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field: " + key)
        result[key] = value
    return result


def exercise():
    return {"suite": SUITE, "rule": RULE, "allowed": sorted(ALLOWED),
            "steps": [{"id": key, "event": event} for key, event, _ in cases()]}


def score(packet):
    """A complete run has one response per step, in order. Preserve every miss."""
    fields = {"suite", "revision", "precision", "harness", "history", "responses"}
    if type(packet) is not dict or set(packet) != fields or packet["suite"] != SUITE:
        raise ValueError("wrong suite or fields")
    config = {k: v for k, v in packet.items() if k != "responses"}
    if any(type(v) is not str or not v.strip() or v.strip() != v for v in config.values()):
        raise ValueError("identify the run")
    rows, expected = packet["responses"], cases()
    if type(rows) is not list or len(rows) != len(expected):
        raise ValueError("incomplete or extra steps")
    results = []
    for row, (key, _, truth) in zip(rows, expected):
        if (type(row) is not dict or set(row) != {"id", "labels"}
                or row["id"] != key or type(row["labels"]) is not list):
            raise ValueError("invalid or displaced step " + key)
        labels = row["labels"]
        if any(type(x) is not str for x in labels) or len(labels) != len(set(labels)):
            raise ValueError("invalid or repeated label at " + key)
        missing, extra = set(truth) - set(labels), set(labels) - set(truth)
        results.append({"id": key, "missing": sorted(missing), "extra": sorted(extra),
                        "exact": not (missing or extra)})
    return dict(config, steps=results, exact_steps=sum(r["exact"] for r in results),
                total=len(results), complete_match=all(r["exact"] for r in results))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", nargs="?", type=Path)
    args = parser.parse_args()
    if args.packet is None:
        print(json.dumps(exercise(), indent=2))
        return 0
    try:
        report = score(json.loads(args.packet.read_text(encoding="utf-8"), object_pairs_hook=unique))
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
    return 0 if report["complete_match"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
