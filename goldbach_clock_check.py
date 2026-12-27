"""Independent sum over multiples, for cross-checking the quotient-block clock."""
from argparse import ArgumentParser
from math import isqrt


def table(limit):
    # Least prime divisor by a sieve independent of the main calculation.
    sp = list(range(limit+1))
    for d in range(isqrt(limit), 1, -1):
        for j in range(d*d, limit+1, d):
            sp[j] = d

    # F(n) totals the fees for *all* d from 1 to n-1.
    # F(n+1)-F(n) = 2 * sum_{j<=n} sigma(j) + 6*n + 2*tau(n) - 2.
    times = [0]*(limit+1)
    sigma = [0]*(limit+1)
    counts = [0]*(limit+1)
    sigma[1] = counts[1] = 1
    partial = 1
    full = 8
    for n in range(2, limit+1):
        p = sp[n]
        D = n//p
        if p == n:
            times[n] = full + n+1
        else:
            # Fix the multiple k, sum d in [D, floor((n-1)/k)] instead.
            base = n-D
            total = n+2-D + 3*base*(base+1)-2*base
            lower = D*(D-1)
            sq = lower*(2*D-1)
            for k in range(1, p):
                u = (n-1)//k
                hi = u*(u+1)
                total += n*(hi-lower) - k*(hi*(2*u+1)-sq)//3 + 2*(u-D+1)
            times[n] = total
        rem = D
        while rem % p == 0:
            rem //= p
        counts[n] = counts[D]+counts[rem]
        sigma[n] = sigma[D]+(n//rem)*sigma[rem]
        partial += sigma[n]
        full += 2*(partial+counts[n]-1)+6*n
    return times, sp


def reach(limit):
    if limit < 4 or limit % 2:
        raise ValueError("expected an even target >= 4")
    times, sp = table(limit)
    t = 30
    i = 0
    for n in range(4, limit+1, 2):
        if n == limit:
            return n-2, 2, t, i
        for p in range(n-2, 1, -1):
            q = n-p
            t += times[p]
            i += 1
            if p == sp[p]:
                t += 1+times[q]
                if q == sp[q]:
                    t += 3*n+17
                    break
                t += n+4-q//sp[q]+2
            else:
                t += p+2-p//sp[p]+2
            t += 2*p+6
        else:
            return 1, n-1, t, i


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int, nargs="?", default=100)
    args = parser.parse_args()
    try:
        p, q, t, i = reach(args.target)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"{i} pair transitions after the 30-step boot")
    print(f"C({p},{q}) at step {t}")
    if p == 1:
        print(f"cycle at step {t+2}")
