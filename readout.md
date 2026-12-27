# Testing a finite Goldbach interval at one instant

[中文说明](goldbach_readout.md) · [Machine](README.md) · [Exact clock](clock.md) · [Time bounds](GoldbachBounds.lean) · [Readout proof](GoldbachReadout.lean) · [Simulator](goldbach_readout.py) · [Time lower bound](density.md)

Start in R at coordinate 0 on an all-zero, two-way infinite tape. The same 18 states and 36 instructions run continuously. An external observer keeps track of time and absolute position. The machine itself has access only to its state and the symbol under its head.

## A signal using no tape cells

**State M at absolute coordinate 1 occurs at some time if and only if the strong Goldbach conjecture has a counterexample.** This is `alarm_iff` in `GoldbachBounce.Clock`. Seeing the state alone would give false alarms. At time 34, for instance, the machine is in M at coordinate 2.

The auxiliary `Guarded.run` disallows a transition from M below coordinate 2. The clock proof checks this restriction along every path to a scheduled checkpoint, including trial division and wraps of the remainder mark. The theorem `safe_before` excludes the signal before every such checkpoint. If every even sum succeeds, the checkpoints occur at unbounded times. If $N$ is the least failure, the machine reaches $C(1,N-1)$, then B at coordinate 2 two steps later, then M at coordinate 1 one step after that. The two phases alternate forever.

## A finite test using one tape cell

For any even $n\ge4$, define the even deadline

$$
D(n)=2\left\lfloor\frac{(n+3)^5}{192}\right\rfloor .
$$

Here $D$ denotes `deadline` in Lean. The [clock notes](clock.md) use $D$ for the greatest proper divisor.

At time **$D(n)+1$ or any later odd time**, inspect the following three facts just once.

1. The state is M.
2. The head is at coordinate 1.
3. The bit at coordinate $n+3$ is 0.

All three hold together if and only if **some even integer from 4 through $n$ has no representation as the sum of two primes**. See `through` and `one_bit`. When the first two conditions hold, the least counterexample $N$ is encoded by a block of ones at coordinates 3 through $N+2$, followed by zeros. The third condition therefore holds exactly when $N\le n$. This prevents a later failure from spoiling the test for an earlier interval.

Two variants use the same deadline. The theorem `finite_threshold` says that all even sums through $n$ pass if and only if the head has visited coordinate $n+4$ strictly before $D(n)$. One can substitute $n+5$ for $n+4$. This requires a history of head positions. For a snapshot at **any even time $t\ge D(n)$**, `single_readout` detects a failure through $n$ exactly when B is at coordinate 2, cell 1 is 1 and cells 2 and $n+3$ are both 0.

## Where the deadline comes from

For $m\ge2$ and $q\ge2$, the even left addend $2m$ has greatest proper divisor $m$. The quotient $\lfloor(2m-1)/d\rfloor$ is 1 for all trial divisors $m\le d\le2m-1$. Substituting into the grouped cost formula gives the exact time to go from $C(2m,q)$ to $C(2m-1,q+1)$, independent of $q$.

$$
\frac{4m(m+1)(m+2)}{3}+6m+12
$$

This is `even_ticks`. More generally `fee_high` and `cost_high` bound the cost $T(a)$ of testing one addend by $6T(a)+19a\le 4a^3+21a^2+6$. Including the return trip, six times the duration of testing a pair is at most $w(p)+w(q)$, where $w(a)=4a^3+21a^2+60$.

On a successful sum, symmetry means the first solution must have $q\le p$. The odd right addends tested thus far do not overlap the odd left addends, except possibly at the midpoint. Even left addends are charged at their exact cost. A failed sum requires a separate estimate that covers the search past the midpoint. See `success_bound` and `failure_bound`.

Assuming all earlier even sums have passed, let $t_k$ be the scheduled time at $C(2k+2,2)$, starting the check of $2k+4$. The theorem `stage_start` gives

$$
180+2k^4+12k^3+40k^2+102k\ \le\ 6t_k ,
$$

$$
90t_k\ \le\ 30k^5+240k^4+725k^3+2250k^2+1435k+2700 .
$$

The first trial of each stage yields the lower bound, with 4 handled separately. Allowing for a complete failed stage and the signal delay after the upper bound gives $D(n)$. This uses no assumptions about the distribution of primes. The bound grows polynomially in the value of $n$, exponentially in its bit length.

## Reproducible examples

| Even bound | Sample time | State | Head | Bit at $n+3$ | Result |
|---:|---:|:---:|---:|:---:|---|
| 4 | 175 | B | 7 | 1 | All pass |
| 12 | 7,911 | L | 3 | 0 | All pass |
| 20 | 67,045 | B | 23 | 1 | All pass |

Each [simulation](goldbach_readout.py) starts on the blank tape and executes every transition to the sample time. The [tests](test_goldbach_readout.py) also use the isolated odd input $C(9,2)$. Its sum 11 has no prime pair, so at time 2,013 the machine is in the M phase of the cycle. Cell 13 reads 1 and cell 15 reads 0. This checks the raw bit filter on both sides of the cutoff. The odd input is outside the blank run and the theorem's hypotheses.

```sh
lake build
python -B -m unittest -v test_goldbach_readout
python -B goldbach_readout.py 12
python -B goldbach_readout.py 20
python -B goldbach_readout.py 1000000 --budget-only
```

For 1,000,000 the `--budget-only` option computes the conservative sample time 10,416,822,917,604,169,479,170,885,419 without simulating the run. The result decides each specified finite interval. It provides no common finite deadline for all even numbers. The machine never halts.
