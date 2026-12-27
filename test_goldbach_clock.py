"""Check the mathematical clock against the live 18-state binary machine."""

import unittest
from itertools import product

from simulate import Machine, observe, replay, event
import goldbach_clock as clock
import goldbach_clock_check as independent


class TestClock(unittest.TestCase):
    def test_independent_summations(self):
        times, least = independent.table(512)
        divisors = clock.factors(512)
        for n in range(2, 513):
            d, cost = clock.reference(n)
            self.assertEqual(d, divisors[n])
            self.assertEqual(n//d, least[n])
            self.assertEqual(cost, times[n])
            self.assertEqual(cost, clock.grouped(n, d))

    def test_raw_pair_times(self):
        measure = clock.Clock(13)
        for p, q in product(range(2, 14), repeat=2):
            with self.subTest(p=p, q=q):
                jump = measure.advance(clock.Point(0, p, q))
                m = Machine.at_pair(p, q)
                raw = observe(m, 6000)
                self.assertEqual(next(raw), (0, (p, q)))
                dt, pair = next(raw)
                self.assertEqual(m.head, 0)
                self.assertEqual(jump, clock.Point(dt, *pair))

    def test_blank_continuous_trace(self):
        direct = list(replay(32))
        timed = [(x.time, (x.p, x.q)) for x in clock.checkpoints(32)]
        self.assertEqual(timed, direct)

    def test_odd_boundary(self):
        measure = clock.Clock(11)
        point = clock.Point(0, 9, 2)
        for _ in range(8):
            point = measure.advance(point)
        self.assertEqual(point, clock.Point(2010, 1, 10))
        self.assertEqual(point.cycle, 2012)
        m = Machine.at_pair(9, 2)
        for _ in range(point.cycle):
            m.step()
        self.assertTrue(event(m))
        for _ in range(8):
            self.assertEqual(m.head, 2)
            m.step()
            self.assertEqual(m.head, 1)
            m.step()
        with self.assertRaises(ValueError):
            measure.advance(point)

    def test_large_anchors(self):
        for n, t, i in [(100, 15270038, 173), (1000, 262961708108, 3031),
                        (10000, 3955660049430358, 49155)]:
            self.assertEqual(clock.reach(n), (clock.Point(t, n-2, 2), i))
            self.assertEqual(independent.reach(n), (n-2, 2, t, i))

    def test_invalid_target(self):
        for f, n in product((clock.reach, independent.reach), (-4, 2, 3, 9)):
            with self.assertRaises(ValueError):
                f(n)


class TestHeadRange(unittest.TestCase):
    def test_exact_range_before_each_checkpoint(self):
        # Match the strict inequality u < t in GoldbachSpace.Scanned.
        m = Machine()
        visited = set()
        for point in clock.checkpoints(32):
            while m.steps < point.time:
                visited.add(m.head)
                m.step()
            with self.subTest(point=point):
                self.assertEqual(m.configuration(),
                                 Machine.at_pair(point.p, point.q).configuration())
                self.assertEqual(visited, set(range(-2, point.p + point.q + 4)))

    def test_two_new_coordinates_per_even_sum(self):
        # Observe only absolute head positions in the raw blank run.
        m = Machine()
        first = {}
        for _ in range(11648):
            first.setdefault(m.head, m.steps)
            m.step()
        for n in range(4, 20, 2):
            start = clock.reach(n)[0].time
            end = clock.reach(n + 2)[0].time
            with self.subTest(n=n):
                self.assertLessEqual(start, first[n + 4])
                self.assertLess(first[n + 4], first[n + 5])
                self.assertLess(first[n + 5], end)
                self.assertEqual(first[n + 4], end - (3*n + 16))
                self.assertEqual(first[n + 5], first[n + 4] + 1)
                steps = list(clock.checkpoints(n + 2))
                winner = steps[-2]
                tp = clock.reference(winner.p)[1]
                tq = clock.reference(winner.q)[1]
                self.assertEqual(first[n + 4], winner.time + tp + tq + 2)
        self.assertEqual((first[16], first[17]), (2508, 2509))


if __name__ == '__main__':
    unittest.main()
