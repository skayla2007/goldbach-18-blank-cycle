"""Blank binary 19-state halt control obtained by splitting Bounce's M."""

from argparse import ArgumentParser

from control import ControlMachine
from prefix import STATES as BASE_STATES
from simulate import SPEC, checkpoint

STATES = BASE_STATES + 'S'
BASE = SPEC['rows']
TABLE = BASE | {'B': ['0LS', BASE['B'][1]], 'S': [BASE['M'][0], '---']}
ROWS = '_'.join(''.join(TABLE[s]) for s in STATES)


def make_machine():
    return ControlMachine(rows=TABLE)


def at_pair(p, q):
    """An isolated diagnostic. An odd sum does not represent a Goldbach failure."""
    return ControlMachine.at_pair(p, q, rows=TABLE)


def report(machine):
    """Check the terminal word 11 0 1^n in physical coordinates and return n."""
    if not machine.halted or machine.state != 'S' or machine.head != 1:
        return None
    n = 0
    while 3 + n in machine.ones:
        n += 1
    if n < 3 or not {0, 1} <= machine.ones:
        return None
    if len(machine.ones) != n + 2:
        return None
    return n


def prefix_index(bound):
    """Smallest nonnegative k with floorTime(k+2)+18 > 6*bound (Split.enough)."""
    if bound < 0:
        raise ValueError('expected a nonnegative step bound')

    def enough(k):
        m = k+2
        return 198 + 2*m**4 + 12*m**3 + 40*m**2 + 102*m > 6*bound

    lo, hi = -1, 1
    while not enough(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return hi


def replay(target=20, limit=20_000_000, start=None):
    """Observe to the requested sum, a larger diagnostic sum, or an S1 halt."""
    if target < 4 or target % 2 or limit < 0:
        raise ValueError('expected an even target >= 4 and a nonnegative step budget')
    machine = at_pair(*start) if start is not None else make_machine()
    threshold = target if start is None else sum(start)+1
    for t in range(limit+1):
        if machine.halted:
            n = report(machine)
            if n is None:
                raise AssertionError('unexpected terminal tape')
            yield t, n
            return
        point = checkpoint(machine)
        if point:
            yield t, point
            if sum(point) >= threshold:
                return
        if t < limit:
            machine.step()
    raise TimeoutError(f'no target or halt in {limit} steps')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=20_000_000)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('target', type=int, nargs='?', default=20)
    group.add_argument('--pair', nargs=2, type=int, metavar=('P', 'Q'))
    group.add_argument('--bound', type=int, help='hypothetical upper bound for defined steps')
    args = parser.parse_args()
    try:
        if args.bound is not None:
            print(f'Conditional cutoff through {2*prefix_index(args.bound)+4}, inclusive')
        else:
            if args.pair:
                print('Isolated diagnostic input. This run says nothing about Goldbach.')
            else:
                print('Blank tape, start state R.')
            for time, result in replay(args.target, args.limit, args.pair):
                if isinstance(result, int):
                    print(f'{time:>10}   S1 halt, terminal word encodes {result}')
                else:
                    p, q = result
                    print(f'{time:>10}   {p:>4} + {q:<4} = {p+q}')
    except (ValueError, TimeoutError) as exc:
        parser.error(str(exc))
