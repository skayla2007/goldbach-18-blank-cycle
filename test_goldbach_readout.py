"""Raw-run checks for the fixed-time readout. The proof covers all even bounds."""

import unittest

from simulate import Machine, checkpoint, event
import goldbach_clock as clock
import goldbach_readout as reader


class ReadoutTests(unittest.TestCase):
    def test_samples(self):
        for n, time, state, head, value in (
            (4, 175, 'B', 7, '1'), (12, 7911, 'L', 3, '0'), (20, 67045, 'B', 23, '1')
        ):
            self.assertEqual(reader.deadline(n)+1, time)
            tm = reader.experiment(n, time)
            self.assertEqual((tm.state, tm.head, str(int(n+3 in tm.ones))), (state, head, value))
            self.assertFalse(reader.reject(tm, n))
            with self.assertRaises(TimeoutError):
                reader.experiment(n, time-1)

    def test_guard_and_threshold(self):
        tm = Machine()
        visited = set()
        for n in range(4, 29, 2):
            while tm.steps < reader.deadline(n):
                visited.add(tm.head)
                if tm.state == 'M':
                    self.assertGreater(tm.head, 1)
                tm.step()
            self.assertIn(n+4, visited)
            self.assertIn(n+5, visited)
            # Check the even and odd versions both at the first opportunity
            # and at two later instants on the same uninterrupted run.
            for _ in range(3):
                self.assertEqual(tm.steps % 2, 0)
                self.assertFalse(event(tm) and tm.head == 2 and n+3 not in tm.ones)
                visited.add(tm.head)
                tm.step()
                self.assertEqual(tm.steps % 2, 1)
                self.assertFalse(reader.reject(tm, n))
                self.assertFalse(reader.alarm(tm))
                visited.add(tm.head)
                tm.step()

    def test_m_is_not_enough(self):
        tm = Machine()
        for _ in range(34):
            tm.step()
        self.assertEqual((tm.state, tm.head), ('M', 2))
        self.assertFalse(reader.alarm(tm))

    def test_even_ticks(self):
        c = clock.Clock(1024)
        for m in range(2, 513):
            for q in (2, 7, 16):
                pt = c.advance(clock.Point(0, 2*m, q))
                self.assertEqual(pt, clock.Point(reader.even_ticks(m), 2*m-1, q+1))
        for m in range(2, 9):
            tm = Machine.at_pair(2*m, 8)
            for _ in range(reader.even_ticks(m)):
                tm.step()
            self.assertEqual(checkpoint(tm), (2*m-1, 9))

    def test_remote_bit(self):
        # An artificial failure on the odd input 11. It exercises the
        # filter for later failures without postulating an even counterexample.
        tm = Machine.at_pair(9, 2)
        for _ in range(2013):
            tm.step()
        for _ in range(6):
            self.assertTrue(reader.alarm(tm))
            self.assertFalse(reader.reject(tm, 10))
            self.assertTrue(reader.reject(tm, 12))
            self.assertEqual(''.join(str(int(x in tm.ones)) for x in range(3, 15)), '1'*11+'0')
            tm.step()
            self.assertTrue(event(tm))
            self.assertEqual(tm.head, 2)
            self.assertFalse(reader.alarm(tm))
            tm.step()

    def test_budget(self):
        for n in (0, 2, 5, 11):
            with self.assertRaises(ValueError):
                reader.deadline(n)
        with self.assertRaises(ValueError):
            reader.even_ticks(1)
        self.assertEqual(reader.deadline(1_000_000)+1, 10_416_822_917_604_169_479_170_885_419)

    def test_stage_bounds(self):
        for point in clock.checkpoints(500):
            n = point.p + point.q
            if point.q == 2:
                k = (n-4)//2
                lo = 180 + 2*k**4 + 12*k**3 + 40*k**2 + 102*k
                hi = 30*k**5 + 240*k**4 + 725*k**3 + 2250*k**2 + 1435*k + 2700
                self.assertLessEqual(lo, 6*point.time)
                self.assertLessEqual(90*point.time, hi)
                if n > 4:
                    self.assertLessEqual(point.time+2, reader.deadline(n-2))


if __name__ == '__main__':
    unittest.main()
