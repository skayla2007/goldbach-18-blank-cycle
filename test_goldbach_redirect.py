"""Cross-check the finite classification, the Lean witness and the three labels."""

from collections import Counter
from pathlib import Path
import re
import unittest

from control import ControlMachine
import goldbach_redirect as redirect
from simulate import Machine


class RedirectTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables, cls.forever = redirect.verify()

    def test_classification(self):
        tables, forever = self.tables, self.forever
        self.assertEqual((len(tables), len(forever)), (7, 3))
        self.assertEqual(forever, redirect.classify(313))
        self.assertEqual(tables, redirect.classify(312))
        with self.assertRaises(ValueError):
            redirect.classify(276)

    def test_all_seven(self):
        actions = Counter()
        for code in self.tables:
            other = ControlMachine(state='A', rows=redirect.unpack(code))
            ref = Machine()
            keys = set()
            for step in range(1, 314):
                self.assertFalse(other.halted)
                keys.add((other.state, other.head in other.ones))
                op = other.instruction[:2]
                other.step()
                ref.step()
                if step <= 312 or code in self.forever:
                    self.assertEqual((ref.head, ref.ones), (other.head, other.ones))
                else:
                    self.assertNotEqual((ref.head, ref.ones), (other.head, other.ones))
                if step == 161:
                    self.assertEqual(len(keys), 36)
            actions[op] += 1
        self.assertEqual(actions, {'0R': 3, '1R': 3, '0L': 1})

    def test_lean_witness(self):
        source = Path(__file__).with_name('ControlVerification.lean').read_text(encoding='utf-8')
        rows = re.findall(
            r'\| \.([A-R]) => if b then ⟨(true|false), \.(left|right), \.([A-R])⟩ '
            r'else ⟨(true|false), \.(left|right), \.([A-R])⟩', source
        )
        self.assertEqual(len(rows), 18)

        def op(bit, direction, state):
            return ('1' if bit == 'true' else '0') + direction[0].upper() + state

        table = {s: [op(*row[3:]), op(*row[:3])] for s, *row in rows}
        code = redirect.canonical(table, 313, 'A')
        self.assertIn(code, self.tables - self.forever)
        self.assertEqual(list(redirect.trace(table, 313, 'A'))[-1], (1, '1R'))

    def test_relabel(self):
        m = Machine()
        _, via_j, via_p = redirect.alternatives()
        j, p = ControlMachine(rows=via_j), ControlMachine(rows=via_p)
        self.assertEqual(len({redirect.canonical(t, 313) for t in redirect.alternatives()}), 3)
        changes = [0, 0]
        samples = []
        for t in range(20_000):
            if t in (10, 11, 24):
                samples.append((m.state, j.state, p.state))
            for i, other in enumerate([j, p]):
                self.assertEqual(m.head, other.head)
                self.assertEqual(m.ones, other.ones)
                h = m.head
                switch = m.state == 'P' and h not in m.ones and (h+1 in m.ones) == i
                changes[i] += switch
                self.assertEqual(other.state, 'C' if switch else m.state)
                other.step()
            m.step()
        self.assertGreater(min(changes), 0)
        self.assertEqual(changes[0], changes[1])
        self.assertEqual([''.join(row) for row in zip(*samples)], ['PPC', 'CPC', 'PCC'])
        self.assertEqual(redirect.BASE['J'][0], '0LP')
        self.assertEqual(redirect.BASE['P'][0], '1LP')


if __name__ == '__main__':
    unittest.main()
