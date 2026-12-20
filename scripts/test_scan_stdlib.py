import unittest

from scan_stdlib import playback_summary


class PlaybackSummaryTest(unittest.TestCase):
    def test_counts_and_qualified_ids(self):
        statuses = ("reproduced", "spurious", "skipped", "timeout", "error")
        rows = [{"id": status, "verdict": "sat",
                 "playback": {"status": status, "detail": "reason"}} for status in statuses]
        rows.append({"id": "other", "verdict": "unsat"})
        summary = playback_summary({"pkg/a": rows, "pkg/b": rows})
        self.assertEqual({name: summary[name] for name in statuses}, dict.fromkeys(statuses, 2))
        for name in ("spurious", "error"):
            self.assertEqual(summary[name + "_ids"], ["pkg/a." + name, "pkg/b." + name])
        self.assertEqual(playback_summary({}), dict.fromkeys(statuses, 0) |
                         {"spurious_ids": [], "error_ids": []})

    def test_rejects_incomplete_sat_rows(self):
        for playback in (None, {}, {"status": "unknown"}, {"status": "skipped", "detail": " "}):
            with self.subTest(playback=playback), self.assertRaisesRegex(ValueError, r"pkg\.F"):
                playback_summary({"pkg": [{"id": "F", "verdict": "sat", "playback": playback}]})
