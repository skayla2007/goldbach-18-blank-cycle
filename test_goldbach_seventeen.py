"""One-mark absolute coordinates, merged transitions and independent diagnostics."""

from pathlib import Path
import unittest

from control import ControlMachine
import goldbach_seventeen as marked
from simulate import Machine, SPEC, checkpoint, event


class SeventeenTests(unittest.TestCase):
    def test_definition(self):
        m = marked.make_machine()
        self.assertEqual(m.configuration(), ('H', 0, {-7}))
        self.assertEqual(len(marked.STATES), 17)
        self.assertEqual(set(marked.STATES), set(SPEC['rows']) - {'E'})
        self.assertEqual(sum(map(len, marked.TABLE.values())), 34)
        self.assertTrue(all(op != '---' and op[2] in marked.STATES
                            for row in marked.TABLE.values() for op in row))
        changes = {(s, b) for s in marked.TABLE for b in (0, 1)
                   if marked.TABLE[s][b] != SPEC['rows'][s][b]}
        self.assertEqual(changes, {('O', 1)})
        self.assertEqual(marked.TABLE['O'][1], '1RM')

    def test_documented_table(self):
        for name in ('seventeen.md', 'goldbach_seventeen.md'):
            self.assertIn(marked.ROWS, Path(__file__).with_name(name).read_text(encoding='utf-8'))

    def test_matching(self):
        m, b = marked.make_machine(), Machine()
        for _ in range(430):
            self.assertFalse(marked.bell(m))
            m.step()
        for _ in range(558):
            self.assertEqual(b.state == 'E' and b.head not in b.ones, b.steps == 3)
            b.step()
        self.assertEqual(checkpoint(m), (8, 2))
        self.assertEqual(checkpoint(b), (8, 2))
        self.assertEqual((m.head, b.head), (-8, 0))
        self.assertEqual(m.ones, set(range(-8, 1)) | {2, 3, 4})
        for _ in range(20_000):
            self.assertFalse(b.state == 'E' and b.head not in b.ones)
            self.assertEqual(m.state, 'M' if b.state == 'E' else b.state)
            self.assertEqual(m.steps, b.steps-128)
            self.assertEqual(m.head, b.head-8)
            self.assertEqual(m.ones, {i-8 for i in b.ones})
            self.assertEqual(marked.bell(m), event(b))
            m.step()
            b.step()

    def test_boundary(self):
        # These synthetic C(1,q) inputs test the signal shape, not the conjecture.
        for q in (2, 3, 9, 22, 121):
            m = marked.at_pair(1, q)
            self.assertEqual((m.head, checkpoint(m)), (-8, (1, q)))
            m.step()
            m.step()
            self.assertTrue(event(m))
            self.assertTrue(marked.bell(m))
            self.assertEqual(marked.report(m), q+1)
            before = m.configuration()
            for state, head, bit in [('B', -6, 0), ('M', -7, 1)]:
                self.assertEqual((m.state, m.head, int(m.head in m.ones)), (state, head, bit))
                m.step()
            self.assertEqual(m.configuration(), before)
            self.assertFalse(m.halted)

    def test_odd_diagnostic(self):
        m = marked.at_pair(9, 2)
        for _ in range(2012):
            self.assertFalse(marked.bell(m))
            m.step()
        self.assertEqual(marked.report(m), 11)
        self.assertIn(10-5, m.ones)
        self.assertNotIn(12-5, m.ones)
        m.ones.add(100)
        self.assertIsNone(marked.report(m))

    def test_m_alone_is_ambiguous(self):
        m = marked.make_machine()
        for _ in range(37):
            m.step()
        self.assertEqual((m.state, m.head), ('M', -7))
        self.assertFalse(marked.bell(m))
        self.assertIsNone(marked.report(m))
        m.step()
        m.step()
        self.assertNotEqual(m.state, 'M')

    def test_prefix(self):
        self.assertEqual(list(marked.replay(10)), [(430, (8, 2))])
        self.assertEqual(list(marked.replay(14))[-1], (2560-128, (12, 2)))
        m = marked.make_machine()
        first = {}
        for t in range(419):
            first.setdefault((m.state, int(m.head in m.ones)), t)
            m.step()
        self.assertEqual(set(first), {(s, b) for s in marked.TABLE for b in (0, 1)})
        self.assertEqual(first['C', 0], 418)

    def test_blank_starts(self):
        for state in marked.STATES:
            m = ControlMachine(state=state, rows=marked.TABLE)
            for _ in range(12):
                m.step()
            if state in 'AI':
                m.step()
                before = m.configuration()
                m.step()
                m.step()
                self.assertEqual(m.configuration(), before)
            else:
                start = m.head
                for k in range(50):
                    self.assertIn(m.state, 'GHP')
                    self.assertEqual(m.head, start-k)
                    self.assertTrue(all(i > m.head for i in m.ones))
                    m.step()

    def test_sample(self):
        for n, t, state, head, bit in (
                (4, 430, 'O', -8, 1), (6, 486, 'A', -8, 0),
                (12, 7782, 'I', -6, 0), (20, 66916, 'B', 14, 1)):
            self.assertEqual(marked.sample(n), t)
            m, failed = marked.experiment(n, t)
            self.assertFalse(failed)
            self.assertEqual((m.steps, m.state, m.head, int(n-5 in m.ones)), (t, state, head, bit))
            with self.assertRaises(TimeoutError):
                marked.experiment(n, t-1)

    def test_invalid_arguments(self):
        for n in (0, 2, 5, 11):
            with self.assertRaises(ValueError):
                marked.sample(n)
        for target, limit in ((8, 1000), (11, 1000), (12, -1)):
            with self.assertRaises(ValueError):
                list(marked.replay(target, limit))
        with self.assertRaises(TimeoutError):
            list(marked.replay(10, 429))


if __name__ == '__main__':
    unittest.main()
