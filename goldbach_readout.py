"""Single-time tests for even prefixes of Goldbach on the 18-state cycle machine."""

from argparse import ArgumentParser

from simulate import Machine


def deadline(n):
    """An even transition count. The M-state test uses deadline(n)+1."""
    if n < 4 or n % 2:
        raise ValueError('expected an even upper bound >= 4')
    return 2*((n+3)**5//192)


def even_ticks(m):
    """Exact duration of every pair with left addend 2*m >= 4."""
    if m < 2:
        raise ValueError('expected m >= 2')
    return 4*m*(m+1)*(m+2)//3 + 6*m + 12


def alarm(machine):
    return machine.state == 'M' and machine.head == 1


def reject(machine, n):
    """Raw predicate. Interpretable at any odd time > deadline(n) on the blank run."""
    return alarm(machine) and n+3 not in machine.ones


def experiment(n, limit=20_000_000):
    """Run the raw machine all the way to the sampling time. No early exit."""
    time = deadline(n)+1
    if time > limit:
        raise TimeoutError(f'{time} transitions required, limit is {limit}')
    machine = Machine()
    for _ in range(time):
        machine.step()
    return machine


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=12)
    parser.add_argument('--limit', type=int, default=20_000_000)
    parser.add_argument('--budget-only', action='store_true')
    args = parser.parse_args()
    n = args.n
    try:
        time = deadline(n) + 1
        print('even bound', n, 'sample time', time)
        if not args.budget_only:
            tm = experiment(n, args.limit)
            print('state', tm.state, 'head', tm.head, 'cell', n+3, 'value', int(n+3 in tm.ones))
            print('failure through bound' if reject(tm, n) else 'all even sums through bound pass')
    except (ValueError, TimeoutError) as error:
        parser.error(str(error))
