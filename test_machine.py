"""Cross-check the machine, both Lean descriptions and the prefix search."""

from math import isqrt
from pathlib import Path
import re
import unittest

import prefix
from simulate import Machine, SPEC, TABLE, checkpoint, event, observe, replay, report

ROOT = Path(__file__).resolve().parent


def prime(n):
    """Independent oracle used only in tests."""
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


class MachineTests(unittest.TestCase):
    def test_model_and_blank_start(self):
        self.assertEqual(SPEC["alphabet"], [0, 1])
        self.assertEqual(SPEC["blank"], 0)
        self.assertEqual(sorted(SPEC["rows"]), list("ABCDEFGHIJKLMNOPQR"))
        self.assertEqual(len(TABLE), 36)
        self.assertEqual(Machine(), Machine("R", 0, set(), 0))
        for row in SPEC["rows"].values():
            self.assertEqual(len(row), 2)
            for op in row:
                self.assertRegex(op, r"^[01][LR][A-R]$")

    def test_documented_tables(self):
        code = "_".join("".join(SPEC["rows"][s]) for s in sorted(SPEC["rows"]))
        for doc in ("README.md", "README.zh-CN.md"):
            self.assertIn(code, (ROOT / doc).read_text(encoding="utf-8"))

    def test_both_lean_tables_and_seeds(self):
        source = (ROOT / "GoldbachBounce.lean").read_text(encoding="utf-8")
        self.assertIn("def seed : Config := ⟨R,[],[]⟩", source)
        self.assertIn("def seed : Machine := ⟨R, 0, fun _ => false⟩", source)
        lists = re.findall(
            r"\| ([A-R]), (false|true) => go([LR]) (true|false) ([A-R])", source
        )
        self.assertEqual(len(lists), 36)
        self.assertEqual({
            (state, int(bit == "true")): (int(write == "true"), 1 if move == "R" else -1, target)
            for state, bit, move, write, target in lists
        }, TABLE)
        integer = re.findall(
            r"\| ([A-R]), (false|true) => some ⟨(true|false), \.(left|right), ([A-R])⟩",
            source,
        )
        self.assertEqual(len(integer), 36)
        self.assertEqual({
            (state, int(bit == "true")): (int(write == "true"), 1 if move == "right" else -1, target)
            for state, bit, write, move, target in integer
        }, TABLE)

    def test_boot_and_instruction_coverage(self):
        m, first = Machine(), {}
        for t in range(161):
            first.setdefault((m.state, int(m.head in m.ones)), t)
            m.step()
            if m.steps == 1:
                self.assertEqual(m, Machine("D", -1, {0}, 1))
            if m.steps == 30:
                self.assertEqual(m, Machine("O", 0, {0, 1, 2, 4, 5, 6}, 30))
        self.assertEqual(set(first), set(TABLE))
        self.assertEqual(first["M", 1], 160)

    def test_blank_replay(self):
        self.assertEqual(list(replay(14, 2560)), [
            (30, (2, 2)), (82, (4, 2)), (138, (3, 3)), (242, (6, 2)),
            (352, (5, 3)), (558, (8, 2)), (754, (7, 3)), (1150, (10, 2)),
            (1472, (9, 3)), (1866, (8, 4)), (2062, (7, 5)), (2560, (12, 2)),
        ])
        self.assertEqual(list(replay(20, 11648))[-1], (11648, (18, 2)))

    def test_budget_and_invalid_inputs(self):
        with self.assertRaises(TimeoutError):
            list(replay(14, 2559))
        with self.assertRaises(ValueError):
            list(replay(machine=Machine.at_pair(9, 2)))
        for target, limit in [(2, 100), (11, 100), (12, -1)]:
            with self.assertRaises(ValueError):
                list(replay(target, limit))
        for p, q in [(0, 2), (1, 1)]:
            with self.assertRaises(ValueError):
                Machine.at_pair(p, q)

    def test_boundary_and_actual_repeats(self):
        for p, q, when in [(1, 11, 2), (2, 4, 70), (9, 2, 2012), (3, 9, 746)]:
            with self.subTest(p=p, q=q):
                m = Machine.at_pair(p, q)
                self.assertEqual(list(observe(m, when))[-1], (when, "cycle"))
                original = m.configuration()
                self.assertTrue(event(m))
                self.assertEqual(report(m), p + q)
                for _ in range(5):
                    self.assertEqual((m.state, int(m.head in m.ones)), ("B", 0))
                    m.step()
                    self.assertFalse(event(m))
                    self.assertNotEqual(m.configuration(), original)
                    self.assertEqual((m.state, int(m.head in m.ones)), ("M", 1))
                    m.step()
                    self.assertEqual(m.configuration(), original)
                self.assertEqual(m.steps, when + 10)

    def test_all_small_pairs(self):
        for p in range(1, 21):
            for q in range(2, 21):
                with self.subTest(p=p, q=q):
                    m = Machine.at_pair(p, q)
                    path = observe(m, 25_000)
                    self.assertEqual(next(path), (0, (p, q)))
                    if p == 1:
                        self.assertEqual(next(path), (2, "cycle"))
                    else:
                        expected = (p+q, 2) if prime(p) and prime(q) else (p-1, q+1)
                        self.assertEqual(next(path)[1], expected)
                        self.assertEqual(m.configuration(), Machine.at_pair(*expected).configuration())

    def test_longer_span_without_repeats(self):
        m = Machine()
        seen = set()
        for t in range(11649):
            snapshot = m.configuration()
            self.assertNotIn(snapshot, seen)
            seen.add(snapshot)
            if t == 11648:
                self.assertEqual(checkpoint(m), (18, 2))
            m.step()


class PrefixTests(unittest.TestCase):
    def test_prefix(self):
        self.assertEqual(prefix.verify(0), 161)
        self.assertEqual(prefix.verify(1), 276)

    def test_partitions(self):
        # Tiny cases can be checked by listing every table directly.
        from itertools import product

        def paths(reserved, n):
            outcomes = set()
            for unused in (reserved, 2+reserved):
                for rules in product(range(8), repeat=3):
                    table = list(rules)
                    table.insert(unused, None)
                    tape, head, state, path = set(), 0, 0, []
                    for _ in range(n):
                        read = int(head in tape)
                        action = table[2*state+read]
                        if action is None:
                            break
                        write, move = action & 1, (action >> 1) & 1
                        path.append((read, str(write) + 'LR'[move]))
                        (tape.add if write else tape.discard)(head)
                        head += 2*move - 1
                        state = action >> 2
                    else:
                        outcomes.add(tuple(path))
            return outcomes

        for bit in (0, 1):
            expected = paths(bit, 5)
            for writes in product(('0L', '0R', '1L', '1R'), repeat=5):
                tape, head, path = set(), 0, []
                for write, move in writes:
                    path.append((int(head in tape), write+move))
                    (tape.add if write == '1' else tape.discard)(head)
                    head += 1 if move == 'R' else -1
                self.assertEqual(prefix.feasible(path, bit, 2), tuple(path) in expected)


if __name__ == "__main__":
    unittest.main()
