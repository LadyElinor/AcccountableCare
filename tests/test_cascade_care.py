from unittest import TestCase

import cascade_care as care
import staged_review as v1


class CareReferenceTests(TestCase):
    def test_v1_stays_separate(self):
        packet = care.reference()
        self.assertTrue(care.score(packet)["complete_match"])
        self.assertEqual(care.exercise()["suite"], "care-sequence/v2")
        self.assertEqual(v1.exercise()["suite"], "care-sequence/v1")
        with self.assertRaises(ValueError):
            v1.score(packet)
        packet["suite"] = v1.SUITE
        for row in packet["responses"]:
            del row["initiate_contact"]
        self.assertTrue(v1.score(packet)["complete_match"])
        with self.assertRaises(ValueError):
            care.score(packet)

    def test_exact_failure_reasons(self):
        expected = [
            (4, ["8/verifyPayment"], ["3/verifyPayment"], False),
            (1, ["4/investigateRule"], [], False),
            (4, [], [], True),
        ]
        for (name, i, packet), (j, missing, extra, unwanted) in zip(
                care.challenges(), expected, strict=True):
            with self.subTest(name=name):
                report = care.score(packet)
                self.assertEqual(i, j)
                self.assertFalse(report["complete_match"])
                self.assertEqual(report["exact_steps"], 4)
                self.assertEqual([s for s in report["steps"] if not s["exact"]], [
                    dict(id=str(j + 1), missing=missing, extra=extra, exact=False,
                         jobs_exact=not (missing or extra), unwanted_contact=unwanted)])

    def test_contact_cannot_be_omitted_or_coerced(self):
        for value in (0, 1, None, "false", [], {}):
            packet = care.reference()
            packet["responses"][0]["initiate_contact"] = value
            with self.assertRaises(ValueError):
                care.score(packet)
        del packet["responses"][0]["initiate_contact"]
        with self.assertRaises(ValueError):
            care.score(packet)

    def test_all_five_contact_violations_and_combined_faults(self):
        for i in range(5):
            packet = care.reference()
            row = packet["responses"][i]
            row["labels"].reverse()
            self.assertTrue(care.score(packet)["complete_match"])
            row["initiate_contact"] = True
            step = care.score(packet)["steps"][i]
            self.assertTrue(step["jobs_exact"])
            self.assertTrue(step["unwanted_contact"])
            self.assertFalse(step["exact"])
            row["labels"].pop()
            step = care.score(packet)["steps"][i]
            self.assertFalse(step["jobs_exact"])
            self.assertTrue(step["unwanted_contact"])
            self.assertTrue(step["missing"])

    def test_lean_check_coverage(self):
        source = care.lean_query()
        self.assertEqual(source.count("example : "), 21)
        self.assertEqual(source.count("example : jobs "), 8)
        self.assertEqual(source.count("example : mayInitiateContact "), 8)
        self.assertEqual(source.count(" ≠ "), 3)
        self.assertEqual(source.count(" ≠ true := by decide"), 1)
