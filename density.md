# How long does it take the head to reach a new coordinate?

[中文说明](goldbach_density.md) · [Machine](README.md) · [Sampling deadline](readout.md) · [Prime count](GoldbachPrimeCount.lean) · [Lower bound](GoldbachDensity.lean)

Start the 18-state machine in R at coordinate 0 on a blank tape. For an even $n\ge4$, let $T(n)$ be the transition count at the head's first visit to $n+4$, if there is one. The [coordinate test](RangeVerification.lean) shows that such a visit occurs exactly when every even number from 4 through $n$ is a sum of two primes. The same bounds apply to visits to $n+5$.

**No constant $c$ guarantees arrival within $cn^4$ steps for every even $n$.** For each natural number $c$, every visit for sufficiently large even $n$ occurs strictly after time $cn^4$. If the head reaches every target, a more precise integer bound gives

$$
T(n)=\Omega(n^4\log n\log\log n).
$$

The bounds count the actual transitions of this table. They impose no restriction on other machines, mathematical proofs, or simulators that compute many transitions at once. Neither direction of the Goldbach conjecture is assumed.

## What Lean checks

The theorems are in `GoldbachBounce.Density`. Let $n=2k+4$ with $k\ge9$. Define

$$
h=\lfloor(k-1)/2\rfloor,\qquad
a=\lfloor\log_2 h /1000\rfloor,\qquad
b=\left\lfloor\log_2(\max(1,a))/2\right\rfloor .
$$

The theorem `lower` says that if the head is at $n+4$ or $n+5$ at time $t$, then

$$
12t\ \ge\ ab h^4 .
$$

The asymptotic notation above summarizes this inequality. The formal proof uses integer arithmetic and integer logarithms throughout. The constants simplify the estimates. In particular, $ab$ stays zero until $h\ge2^{4000}$. For small examples, use the [quartic stage bound](readout.md) or the [exact clock](clock.md).

The theorem `superquartic` gives the strict eventual inequality $cn^4<t$ for every actual visit. The corollary `no_quartic` rules out a uniform quartic arrival guarantee. The theorem `subroot` also applies if some targets are unreachable. For each natural number $c$ there is a time $T$ such that for every $t\ge T$ and every coordinate $x$ visited strictly before $t$, we have $c|x|^4<t$. The farthest distance ever reached from the origin before time $t$ is thus $o(t^{1/4})$, whether the head eventually enters a cycle or keeps completing stages.

The [verification module](DensityVerification.lean) combines both time bounds in `first_window`. For each natural number $c$ there is a threshold $n_0$. For any even $n\ge n_0$ and either $x=n+4$ or $x=n+5$, the following statements are equivalent.

- All even sums from 4 through $n$ have a prime pair.
- The first visit to $x$ exists, and its time $t$ satisfies

$$
cn^4<t<2\left\lfloor\frac{(n+3)^5}{192}\right\rfloor .
$$

If $N$ is the least counterexample, both target coordinates are unreachable for every even $n\ge N$. The lower bound concerns arrival at these coordinates. It leaves open whether some other observation could decide a given interval earlier.

## Why the lower bound grows faster than a quartic

1. Consider the $h$ stages indexed by $h+1\le j\le2h$, each testing $2j+4$. A prime pair with right addend $q\le2m$ has left addend $p\le4h+4$. With $\pi(u)$ counting the primes up to $u$, at most $\pi(2m)\pi(4h+4)$ ordered pairs fit. Counting every possible pair for a sum can only increase this bound on the number of stages.
2. The theorem `count_bound` proves $e\pi(u)\le5u$ whenever $2^{2e}\le u$. The product of primes in $(d,2d]$ divides the central binomial coefficient, which is at most $2^{2d}$. Induction on powers of two bounds the product of all primes through $u$, and the proof separately accounts for the primes up to $2^e$.
3. Under the conditions $h\ge4$, $0<2m\le h$, $2^{2e}\le4h+4$, $2^{2f}\le2m$ and $500m\le ef$, the small right addends can cover at most half the stages. In `lower`, take $m=ab$, $e=500a$ and $f=b$. If $ab=0$, the inequality is immediate.
4. In at least half the stages the machine tries every right addend from 2 through $2m$. Count only $q=2,4,\ldots,2m$. Their left addends are all even and at least $h$. The [exact even cost](GoldbachBounds.lean) gives at least $h^3/6$ transitions for each such pair, for a total of at least $mh^4/12$. These transitions occur even if the first solution has $q=2m+1$.
5. Finally, [`footprint`](GoldbachSpace.lean) rules out an earlier visit to $n+4$ or $n+5$ before these $h$ stages finish. This links the counting argument to the actual head positions on the same continuous blank run.

If all stages pass, first arrival times lie between this lower bound and the [quintic upper bound](readout.md). Their exact growth rate remains open.

## Reproduce

Run these commands at the repository root. The proofs require Lean 4.36 and its standard library. The last command uses Python 3.10 or newer.

```sh
lake build DensityVerification
lake build
python -B -m unittest -v
```

The first command checks the prime estimate, the time and space bounds and the first visit window, printing their axiom dependencies. The second checks all Lean modules. The Python tests cover the machine, the clock and finite examples. The general inequalities are proved in Lean.
