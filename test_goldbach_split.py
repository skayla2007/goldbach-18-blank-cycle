"""Check the separate 19-state halting control against the original table."""

from pathlib import Path
import unittest

import goldbach_split as split
import simulate as bounce


class SplitTests(unittest.TestCase):
    def test_changes(self):
        self.assertEqual(len(split.STATES), 19)
        base = bounce.SPEC['rows']
        changed = {(s, b) for s in base for b in (0, 1)
                   if split.TABLE[s][b] != base[s][b]}
        self.assertEqual(changed, {('B', 0)})
        self.assertEqual(set(split.TABLE), set(split.STATES))
        stops = {(s, b) for s in split.TABLE for b in (0, 1) if split.TABLE[s][b] == '---'}
        self.assertEqual(stops, {('S', 1)})
        self.assertEqual(split.TABLE['B'][0], '0LS')
        self.assertEqual(split.TABLE['S'][0], split.TABLE['M'][0])
        self.assertEqual(split.TABLE['M'], ['0LG', '1RB'])
        self.assertEqual(split.TABLE['F'][0], '1LM')

    def test_documented_tables(self):
        for f in ('split.md', 'goldbach_split.md'):
            self.assertIn(split.ROWS, Path(__file__).with_name(f).read_text(encoding='utf-8'))

    def compare(self, m, n, count):
        for t in range(count + 1):
            self.assertEqual(m.state, 'M' if n.state == 'S' else n.state)
            self.assertEqual((m.head, m.steps), (n.head, n.steps))
            self.assertEqual(m.ones, n.ones)
            if t < count:
                self.assertFalse(n.halted)
                m.step()
                n.step()

    def test_blank(self):
        m, n = bounce.Machine(), split.make_machine()
        self.compare(m, n, 2560)
        self.assertEqual(bounce.checkpoint(n), (12, 2))
        self.assertIsNone(split.report(n))
        self.assertEqual(list(split.replay(14)), list(bounce.replay(14)))

    def test_diagnostic(self):
        m, n = bounce.Machine.at_pair(9, 2), split.at_pair(9, 2)
        self.compare(m, n, 2012)
        self.assertTrue(bounce.event(m))
        self.assertFalse(n.halted)
        self.compare(m, n, 1)
        self.assertTrue(n.halted)
        self.assertEqual((n.state, n.head), ('S', 1))
        self.assertEqual(split.report(n), 11)
        self.assertEqual(list(split.replay(start=(9, 2)))[-1], (2013, 11))

    def test_boundary(self):
        for q in range(2, 30):
            m = split.at_pair(1, q)
            for state, bit in (('O', 1), ('E', 1), ('B', 0)):
                self.assertFalse(m.halted)
                self.assertEqual((m.state, int(m.head in m.ones)), (state, bit))
                m.step()
            self.assertEqual(m.steps, 3)
            self.assertTrue(m.halted)
            self.assertEqual(split.report(m), q+1)
            self.assertEqual(m.ones, {0, 1} | set(range(3, q+4)))
            before = m.configuration()
            m.step()
            self.assertEqual(m.configuration(), before)
            self.assertEqual(m.steps, 3)

    def test_budget(self):
        with self.assertRaises(TimeoutError):
            list(split.replay(start=(9, 2), limit=2012))
        self.assertEqual(list(split.replay(start=(9, 2), limit=2013))[-1], (2013, 11))
        self.assertEqual(list(split.replay(start=(1, 26)))[-1], (3, 27))
        self.assertEqual(list(split.replay(start=(7, 5)))[-1], (498, (12, 2)))
        for target, limit in [(2, 100), (11, 100), (12, -1)]:
            with self.assertRaises(ValueError):
                list(split.replay(target, limit))

    def test_malformed_tape(self):
        for cell in (-1, 0, 1, 2, 4, 12):
            m = split.at_pair(1, 6)
            for _ in range(3):
                m.step()
            self.assertEqual(split.report(m), 7)
            m.ones.symmetric_difference_update({cell})
            self.assertIsNone(split.report(m))

    def test_cutoff(self):
        for bound in [0, 1, 100, 10**6, 10**24, 10**210]:
            k = split.prefix_index(bound)
            def cost(m):
                return 198 + 2*m**4 + 12*m**3 + 40*m**2 + 102*m
            self.assertGreater(cost(k+2), 6*bound)
            if k:
                self.assertLessEqual(cost(k+1), 6*bound)
        self.assertEqual(2*split.prefix_index(10**24)+4, 2_632_146)
        with self.assertRaises(ValueError):
            split.prefix_index(-1)


if __name__ == '__main__':
    unittest.main()
