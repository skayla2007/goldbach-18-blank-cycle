# A 17-state derivative with a single initial mark

[中文说明](goldbach_seventeen.md) · [Blank original](README.md) · [Unique E0](GoldbachMerge.lean) · [17-state proof](GoldbachSeventeen.lean) · [Readout proofs](SeventeenVerification.lean) · [Simulator](goldbach_seventeen.py)

**This machine repeats a complete configuration if and only if strong Goldbach has a counterexample.** Equality includes the control state, the absolute head coordinate and the entire tape. Repetition exactly two steps apart is equivalent to the same statement. All 34 instructions are defined. The machine always runs forever.

**One initial mark is required.** Start in state H, head at coordinate 0, with a 1 at $-7$ and zeros everywhere else on a single two-way infinite binary tape. The mark is independent of the number being checked. The construction saves a working state at the cost of this fixed initial input. It makes no claim about blank-tape $BB(17)$ or state minimality.

## Table

Keep the original names A, B, C, D, F, G, H, I, J, K, L, M, N, O, P, Q and R. Each row gives the instructions for reading 0 and 1, respectively.

    1RK1RA_0LM0RB_1LP1RC_0RO1LQ_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LP0RC_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_1LP0LR_0LD1LQ_1LD1LR

Remove E and redirect O1 from `1RE` to `1RM`. The remaining instructions stay unchanged. Lean's `Control` type excludes E, including the next state of every instruction.

## Why merging creates no false cycle

1. `Merge.first` proves that in the original blank run E reads 0 exactly once, after three transitions. An auxiliary guard in a list representation allows E0 only if the left list has length three and the right list is empty. The represented interval already has width at least ten from time 30 onward. The guard is used only in the proof.
2. `Seventeen.boot` checks all 430 moves from the marked tape to $C(8,2)$. The head is in O at $-8$ with the word $1^9 0\,1^3$ surrounded by zeros. The blank original reaches the corresponding pair at coordinate 0 after 558 moves, having completed 4, 6 and 8.
3. `synchronized` proves that for every natural number $u$, the marked run at time $430+u$ agrees with the original at time $558+u$ after shifting the tape and head eight cells left and relabeling E as M. Both E1 and M1 execute `1RB`.
4. `recover` shifts a compressed configuration back and executes one original transition treating M as M. This recovers the correct next configuration even when the original state was E. If two compressed configurations coincide, their original successors coincide. Any repetition during startup persists when both endpoints are advanced 430 more steps. Conversely, an original repeat can also be advanced into the synchronized interval.

The theorems `counterexample_iff`, `repeats_iff` and `two_cycle_iff` cover startup and the entire infinite run. They require no external verification of Goldbach up to any bound.

## Recognizing and reading a failure

The [verification module](SeventeenVerification.lean) proves that **B reading 0 at absolute coordinate $-6$ occurs somewhere on the one-mark run if and only if a counterexample exists**. The full configuration at each signal returns two transitions later. The length of the consecutive block of ones starting at $-5$ gives the least even counterexample. See `bell_iff`, `bell_returns`, `bell_reads_least` and `report_iff`. Only the external observer uses coordinates.

In the original blank run, M at coordinate 1 indicates failure. Translating this directly to M at $-7$ would also detect ordinary uses of E after the merge. The marked run already reaches M at $-7$ after 37 moves, and the state two steps later differs from M (`m_example`). B avoids the ambiguity. In the original, B reading 0 at 2 necessarily leads to M at 1, so its left neighbor must be 1. B remains a distinct state under the merge. The proof checks the 430 moves before synchronization separately.

### A snapshot of a finite interval

For even $n\ge4$, shift the [even sampling deadline](readout.md) by 128 transitions and allow time for synchronization.

$$
S(n)=\max\left(430,\ 2\left\lfloor\frac{(n+3)^5}{192}\right\rfloor -128\right).
$$

At $S(n)$ or **any later even time**, a failure among the even sums from 4 through $n$ exists exactly when **the state is B, the head is at $-6$ and both cells $-6$ and $n-5$ are 0**. This test reads two tape bits. If $N$ is the least failure, the right block at the signal runs from $-5$ through $N-6$. The bit at $n-5$ thus distinguishes $N\le n$ from $N>n$. See `through` and `even_readout`.

| Even bound | Sample time | State | Head | Bit at $n-5$ | Result |
|---:|---:|:---:|---:|:---:|---|
| 4 | 430 | O | −8 | 1 | All pass |
| 12 | 7,782 | I | −6 | 0 | All pass |
| 20 | 66,916 | B | 14 | 1 | All pass |

The simulator executes every transition from the one-mark start. Each bound has its own sampling time. The full conjecture remains open.

## Changing the initial state on a blank tape

The theorem `blank_classification` covers every start state of this particular table on an entirely blank tape. For A and I, configurations at times 13 and 15 agree. For the other 15 starts, at time 12 the state is G, H or P and the tape at and left of the head is blank. The head moves left on every subsequent step. Neither behavior initiates the search described here.

On the specified one-mark input, `no_spare` and `last_new` show that the first 419 transitions use all 34 state-symbol pairs. C0 first executes at time 418. Simply deleting any instruction while keeping the rest would therefore cause a halt in that prefix.

## Reproduce

Run these commands from the repository root. Lean 4.36 and Python 3.10 or newer each need only their standard library. The simulator and Lean both use initial head coordinate 0 and mark coordinate $-7$.

```sh
lake build SeventeenVerification
python -B goldbach_seventeen.py 14
python -B goldbach_seventeen.py --through 12
python -B -m unittest -v test_goldbach_seventeen
```

The first Python command observes entry to 14 at time 2,432 with even sums through 12 completed. The second samples time 7,782 to test through 12. Only the observer stops in either case. The [tests](test_goldbach_seventeen.py) also initialize $C(9,2)$ directly to exercise the failure branch on the odd sum 11. This diagnostic lies outside the prescribed one-mark run.
