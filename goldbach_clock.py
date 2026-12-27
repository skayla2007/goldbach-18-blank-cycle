"""Exact transition counts for GoldbachBounce, via the divisors of each addend.

The run starts at t=0 on an empty tape, reaches C(2,2) at t=30, then
continues without reloading. All integers are unbounded. See GoldbachClock.lean.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt


def fee(n, d):
    """One trial, counting the final exit at its full (nondividing) cost."""
    h, r = divmod(n - 1, d)
    return d*h*(d*(h-1) + 2*(r+1)) + 6*(n-d) + 2*(h-1)


def reference(n):
    """Direct translation of Clock.cost, independent of the grouped summation."""
    if n < 2:
        raise ValueError('an addend must be >= 2')
    d = next(i for i in range(n-1, 0, -1) if n % i == 0)
    return d, n+2-d + sum(fee(n, i) for i in range(d, n))


def grouped(n, d):
    """Cost for one addend, given its largest proper divisor d.

    Group consecutive divisors with the same floor((n-1)/i). Use integer
    sums of i and i^2 on each group, including the endpoint d.
    """
    total = n+2-d
    hi = n-1
    while hi >= d:
        h = (n-1)//hi
        lo = max(d, (n-1)//(h+1)+1)
        count = hi-lo+1
        linear = (lo+hi)*count//2
        square = (hi*(hi+1)*(2*hi+1) - (lo-1)*lo*(2*lo-1))//6
        total += ((6*n+2*h-2)*count + (2*n*h-6)*linear - h*(h+1)*square)
        hi = lo-1
    return total


def factors(limit):
    """d(n)=n divided by the least prime factor, d(n)=1 for primes."""
    largest = [1]*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if largest[p] == 1:
            for n in range(p*p, limit+1, p):
                if largest[n] == 1:
                    largest[n] = n//p
    return largest


@dataclass(frozen=True)
class Point:
    time: int
    p: int
    q: int

    @property
    def cycle(self):
        """Time at B in the trap if this is the last unsuccessful pair."""
        return self.time + 2 if self.p == 1 else None


class Clock:
    def __init__(self, limit):
        self.divisors = factors(limit)
        self.costs = [0]*(limit+1)

    def cost(self, n):
        if not self.costs[n]:
            self.costs[n] = grouped(n, self.divisors[n])
        return self.costs[n]

    def advance(self, point):
        """Compute the next pair using the three return paths of Clock.pairTime."""
        t, p, q = point.time, point.p, point.q
        if min(p, q) < 2:
            raise ValueError('advance needs p,q >= 2')
        d, e = self.divisors[p], self.divisors[q]
        t += self.cost(p)
        if d > 1:
            t += 2*p + (p+2-d) + 8
        else:
            t += self.cost(q)
            if e == 1:
                return Point(t + 3*(p+q) + 18, p+q, 2)
            t += 3*p + (q+2-e) + 11
        return Point(t, p-1, q+1)


def checkpoints(target):
    """From the first pair to the first pair at target, or a failure boundary."""
    if target < 4 or target % 2:
        raise ValueError('expected an even target >= 4')
    clock = Clock(target)
    point = Point(30, 2, 2)
    yield point
    while point.p+point.q < target and point.p >= 2:
        point = clock.advance(point)
        yield point


def reach(target):
    """Return the last checkpoint and the number of pair-to-pair paths used."""
    for count, point in enumerate(checkpoints(target)):
        pass
    return point, count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('target', type=int, nargs='?', default=100)
    parser.add_argument('--all', action='store_true', help='list every pair')
    args = parser.parse_args()
    try:
        for count, point in enumerate(checkpoints(args.target)):
            if args.all:
                print(f'{point.time:>18}  C({point.p},{point.q})')
        print(f'{count} pair transitions after the 30-step boot')
        print(f'C({point.p},{point.q}) at step {point.time}')
        if point.cycle is not None:
            print(f'cycle at step {point.cycle}')
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
