# Exact transition counts and the range of the head

[中文说明](goldbach_clock.md) · [Machine](README.md) · [Lean clock](GoldbachClock.lean) · [Quotient grouping](goldbach_clock.py) · [Independent calculation](goldbach_clock_check.py)

One step is one transition of the 18-state machine. Time starts at zero on a blank tape in R. The first checkpoint $C(2,2)$ occurs at time 30. We can compute the times of subsequent checkpoints using integer arithmetic, without changing the machine. All theorem names below belong to `GoldbachBounce.Clock`.

## Cost of a single primality test

For $n\ge2$, let $D(n)$ be the greatest positive divisor strictly less than $n$. It equals one for primes. Measuring from the O entry to the D decision, the number of transitions is

$$
T(n)=n+2-D(n)+\sum_{d=D(n)}^{n-1} F(n,d).
$$

Write $n-1=dh+r$ with $0\le r<d$. The fee for each trial is

$$
F(n,d)=dh\bigl(d(h-1)+2(r+1)\bigr)+6(n-d)+2(h-1).
$$

The initial sweep costs $n+1$ transitions. Each trial moves the remainder mark $i=n-1-d$ times. Write $i=dj+r$. The cost of the moves, including wraps, is $d(j+1)(dj+2r)+2dj+5i+2j$ by `Guarded.manyPass`. Adding preparation and the transfer to the next trial gives the fee above. The final trial exits on finding a factor, saving $D(n)-1$ steps.

For a fixed quotient $h$, the fee is a quadratic in $d$,

$$
F(n,d)=6n+2h-2+(2nh-6)d-h(h+1)d^2.
$$

The [main calculation](goldbach_clock.py) groups consecutive trial divisors with the same quotient and sums this expression on each interval. Theorems `expanded` and `grouped` prove the associated identities with denominators cleared.

## From one pair to the next

Let $d=D(p)$, $e=D(q)$, where $p,q\ge 2$. The times below include the return path.

| Condition | Destination | Transitions |
| --- | --- | --- |
| $d>1$ | $C(p-1,q+1)$ | $T(p)+3p+10-d$ |
| $d=1,e>1$ | $C(p-1,q+1)$ | $T(p)+T(q)+3p+q+13-e$ |
| $d=e=1$ | $C(p+q,2)$ | $T(p)+T(q)+3(p+q)+18$ |

If the machine reaches $C(1,q)$, two more transitions put it in the B phase of the cycle. Thereafter the head alternates between coordinates 2 and 1. The calculator stops listing new pairs, while the machine keeps running.

[GoldbachClock.lean](GoldbachClock.lean) proves the individual costs (`check`, `pairTime`), the induction from the blank start (`valid`, `blank_time`), and the absolute coordinates and times of the checkpoints and failure signal (`anchored`, `anchored_signal`). These statements establish reachability at the given times. They do not require that no other intermediate configuration could be decoded as a pair.

## What one head coordinate tells us

For an even $n\ge4$, [`threshold`](GoldbachFrontier.lean) and [`threshold_even`](RangeVerification.lean) prove that these three statements are equivalent.

* Every even number from 4 through $n$ has a prime pair.
* The head ever reaches the absolute coordinate $n+4$.
* The head ever reaches the absolute coordinate $n+5$.

Either coordinate alone suffices. A [proved sampling deadline](readout.md) gives a finite test. If the head has never reached the chosen coordinate strictly before that deadline, the interval contains a failure. [`right_unbounded`](GoldbachFrontier.lean) shows that the head reaches every nonnegative coordinate if and only if strong Goldbach holds. [`range_iff`](RangeVerification.lean) gives the exact alternative. For any natural number $N$, the set of all coordinates ever visited is precisely the integer interval $[-2,N+3]$ if and only if $N$ is the least even counterexample.

Here is why. The clock proves that each scheduled checkpoint is at head coordinate 0. An auxiliary run in `Guarded` rejects any move left of −2 and any transition from M at a head coordinate less than 2. It also checks the [neighboring bits during resets](redirect.md) at J0, C0 and P0, and restricts E0 to a [startup pattern](GoldbachMerge.lean). Its successful trajectories correspond step for step to the genuine two-way tape by `Guarded.physical`. The physical transition table has no boundary rule. The [`footprint`](GoldbachSpace.lean) theorem shows that at a scheduled $C(p,q)$ at time $t$, the coordinates visited at times $0\le u<t$ are exactly $[-2,p+q+3]$. At a failed stage $N$, the head reaches $C(1,N-1)$ and then moves only between coordinates 1 and 2. The interval cannot grow further.

### First visits to the two new cells

Suppose a scheduled checkpoint $C(p,q)$ at time $t$ has two prime addends and $n=p+q$. Let $s$ be the time of the next scheduled checkpoint $C(n,2)$. Theorems `frontier_run` and `first_two` in [GoldbachFirst.lean](GoldbachFirst.lean) determine the **first** visits from the blank start.

$$
t_{n+4}=t+T(p)+T(q)+2=s-(3n+16),\qquad t_{n+5}=t_{n+4}+1.
$$

For $12=7+5$, $t=2062$, $T(7)=314$ and $T(5)=130$. The first visits to 16 and 17 are at 2,508 and 2,509 respectively. The machine reaches $C(12,2)$ at 2,560 and starts testing 14. [`example12`](RangeVerification.lean) checks all three times in Lean.

## Computational cross-checks

| Sum whose test begins | Pair-to-pair transitions | Total transitions since blank |
| ---: | ---: | ---: |
| 4 | 0 | 30 |
| 14 | 11 | 2,560 |
| 100 | 173 | 15,270,038 |
| 1,000 | 3,031 | 262,961,708,108 |
| 10,000 | 49,155 | 3,955,660,049,430,358 |
| 100,000 | 699,241 | 55,999,642,911,462,597,514 |
| 1,000,000 | 9,402,277 | 741,833,434,435,648,433,726,360 |

The last row reaches $C(999998,2)$. This covers the even sums **through 999,998**. Both Python programs evaluated the large entries using exact integers. We did not evaluate the million case in Lean or simulate every individual transition for that row.

The [independent calculator](goldbach_clock_check.py) uses a separate sieve and a sum over multiples. It imports no code from the main calculation. Its arithmetic uses

$$
F(n,d)=6(n-d)-2+\sum_{1\le k,\,kd<n} (2d(n-kd)+2).
$$

For composite $n$, exchanging the sums over $k$ and $d$ leaves $k$ ranging from 1 to one less than the least prime factor. For prime $n$, every $d<n$ contributes. Writing $U(n)=\sum_{1\le d<n}F(n,d)$ gives $U(2)=8$ and

$$
U(n+1)-U(n)=2\sum_{j=1}^n\sigma(j)+6n+2\tau(n)-2,
$$

where $\sigma(j)$ sums the positive divisors and $\tau(j)$ counts them. These finite computations leave strong Goldbach open.

## Reproduce

From the repository root, build the proofs and run the [clock tests](test_goldbach_clock.py) against direct simulation. The last two commands repeat the computations for one million and may take several minutes.

```sh
lake build
python -B -m unittest -v test_goldbach_clock
python -B goldbach_clock.py 14 --all
python -B goldbach_clock.py 1000000
python -B goldbach_clock_check.py 1000000
```
