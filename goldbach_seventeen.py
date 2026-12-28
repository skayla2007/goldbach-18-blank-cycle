"""17-state derivative. Start in H at 0 with a single 1 at -7."""

from argparse import ArgumentParser

from control import ControlMachine
from goldbach_readout import deadline
from simulate import SPEC, checkpoint

STATES = 'ABCDFGHIJKLMNOPQR'
TABLE = {s: [op.replace('E', 'M') for op in SPEC['rows'][s]] for s in STATES}
ROWS = '_'.join(''.join(TABLE[s]) for s in STATES)


def make_machine():
    """Use the same absolute coordinates as the Lean definition of seed."""
    return ControlMachine(state='H', head=0, ones={-7}, rows=TABLE)


def at_pair(p, q):
    """Place an isolated checkpoint at -8, aligned with the synchronized run."""
    m = ControlMachine.at_pair(p, q, rows=TABLE)
    m.head = -8
    m.ones = {i-8 for i in m.ones}
    return m


def bell(m):
    """The B-phase signal on the stated one-mark run."""
    return m.state == 'B' and m.head == -6 and -6 not in m.ones


def report(m):
    """Decode the unary right block. The global interpretation assumes the one-mark start."""
    if not bell(m):
        return None
    n = 0
    while n-5 in m.ones:
        n += 1
    if any(i >= n-5 for i in m.ones):
        return None
    return n


def sample(n):
    """The even sampling time from Seventeen.through."""
    return max(430, deadline(n)-128)


def experiment(n, limit=2_000_000):
    """Return the snapshot and finite-prefix rejection bit after exactly sample(n) steps."""
    t = sample(n)
    if t > limit:
        raise TimeoutError(f'{t} transitions required, limit is {limit}')
    m = make_machine()
    for _ in range(t):
        m.step()
    return m, bell(m) and n-5 not in m.ones


def replay(target=20, limit=2_000_000):
    """Observe one continuous run until entry to target or the B-phase signal."""
    if target < 10 or target % 2 or limit < 0:
        raise ValueError('expected an even target >= 10 and a nonnegative limit')
    m = make_machine()
    for _ in range(limit+1):
        if bell(m):
            n = report(m)
            if n is None:
                raise AssertionError('unexpected tape at the signal')
            yield m.steps, n
            return
        if point := checkpoint(m):
            yield m.steps, point
            if sum(point) >= target:
                return
        if m.steps < limit:
            m.step()
    raise TimeoutError(f'no target or cycle signal in {limit} steps')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=2_000_000)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('target', type=int, nargs='?', default=20,
                       help='observe until entry to this even sum (at least 10)')
    group.add_argument('--through', type=int, metavar='N',
                       help='test even sums from 4 through N using one snapshot')
    args = parser.parse_args()
    print('One mark at -7, head at 0, state H. The machine never halts.')
    try:
        if args.through is not None:
            n = args.through
            m, reject = experiment(n, args.limit)
            print(f'Step {m.steps}, state {m.state}, head {m.head}, '
                  f'cell {n-5} = {int(n-5 in m.ones)}')
            print(f'Failure through {n}' if reject else f'All even sums through {n} pass')
            return
        for t, point in replay(args.target, args.limit):
            if isinstance(point, int):
                print(f'{t:>10}   Cycle signal, least counterexample {point}')
            else:
                p, q = point
                print(f'{t:>10}   {p:>4} + {q:<4} = {p+q}')
    except (TimeoutError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
