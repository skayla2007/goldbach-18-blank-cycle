"""Independent move and state windows for the blank-tape cycle criterion."""

from itertools import product
import unittest

from simulate import Machine, SPEC, event


def observations(machine, steps):
    """Record only directions and control states. Time zero precedes the first step."""
    directions = []
    states = [machine.state]
    for _ in range(steps):
        before = machine.head
        machine.step()
        directions.append({-1: "L", 1: "R"}[machine.head - before])
        states.append(machine.state)
    return "".join(directions), "".join(states)


def mm_windows(states):
    """Test both possible starting parities."""
    return [i for i in range(len(states) - 2) if states[i] == states[i + 2] == "M"]


class MonitorTests(unittest.TestCase):
    def test_blank_windows(self):
        directions, states = observations(Machine(), 161)
        self.assertEqual({directions[i:i+2] for i in range(10)}, {"LL", "LR", "RL", "RR"})
        first = {}
        for i in range(len(directions) - 2):
            first.setdefault(directions[i:i+3], i)
        self.assertEqual(first, {
            "LRR": 0, "RRR": 1, "RRL": 7, "RLL": 8,
            "LLL": 9, "LLR": 16, "RLR": 158,
        })
        self.assertEqual(mm_windows(states), [])

    def test_diagnostic_windows(self):
        for p, q, signal in [(1, 11, 2), (9, 2, 2012)]:
            with self.subTest(p=p, q=q):
                directions, states = observations(Machine.at_pair(p, q), signal + 6)
                self.assertEqual(directions.find("LRL"), signal)
                self.assertEqual(directions[signal:], "LRLRLR")
                self.assertEqual(mm_windows(states), [signal + 1, signal + 3])

    def test_local_equivalences(self):
        # Before the third move, the head never reads outside [-2, 2].
        for state in SPEC["rows"]:
            for bits in product((0, 1), repeat=5):
                ones = {i for i, bit in enumerate(bits, -2) if bit}
                m = Machine(state, 0, ones)
                bow = event(m)
                other = state == "M" and 0 in ones and 1 not in ones
                directions, states = observations(m, 3)
                self.assertEqual(directions == "LRL", bow)
                self.assertEqual(0 in mm_windows(states), other)


if __name__ == "__main__":
    unittest.main()
