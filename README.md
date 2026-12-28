# An 18-state blank-tape Goldbach machine

[中文说明](README.zh-CN.md) · [Transition table](machine.json) · [Lean proof](GoldbachBounce.lean) · [Main theorems](Verification.lean) · [Simulator](simulate.py) · [Clock and range](clock.md) · [Timed readout](readout.md) · [Time lower bound](density.md) · [313 moves](redirect.md) · [17 states with one mark](seventeen.md) · [19-state appendix](split.md)

**This run repeats a complete configuration if and only if the strong Goldbach conjecture has a counterexample.** If that happens, the head moves back and forth forever between two adjacent cells. At the cycle signal, the length of the block of ones to the right gives the **least** even counterexample.

The machine starts in **R** at coordinate **0** on an entirely blank tape. It has 18 working states, two symbols, a single two-way infinite tape and one head. Each instruction reads and writes just the current cell, then moves left or right by one. All 36 instructions are defined. **The machine always runs forever.** This leaves the ordinary blank-tape halting problem for Goldbach at 18 states open. The usual halting-time bound $BB(18)$ does not decide whether a configuration repeats here.

## What Lean proves

Let $X_t$ consist of the control state, the absolute integer head coordinate and the contents of every tape cell after $t$ transitions. Let $G$ mean that every even integer $n\ge4$ is a sum of two primes. In the namespace `GoldbachBounce.IntegerTape` the following statements apply to the same uninterrupted blank run.

| Observation | Equivalent statement | Lean theorem |
| --- | --- | --- |
| $X_i = X_j$ for some $i<j$ | A counterexample exists | `counterexample_iff_same` |
| All the $X_t$ are distinct | $G$ | `strong_goldbach_iff` |
| $X_t = X_{t+2}$ for some $t$ | $\neg G$ | `two_cycle_iff` |
| State B scans a 0 with a 1 immediately to the left | $\neg G$ | `event_iff` |
| That signal occurs with exactly $n$ consecutive ones to the right, then only zeros | $n$ is the least even counterexample | `reports_iff` |
| Arbitrarily long blocks of ones occur starting at the head | $G$ | `long_iff` |

`neverHalts` is unconditional. `signal_reads_least` shows that **every** occurrence of the signal in the blank run has a right block of the specified form. These equivalences leave the truth of $G$ undecided. No state minimality is claimed.

## Detecting the cycle without reading the tape

Watch the head one step at a time. **Left, right, left** (`LRL`) occurs somewhere on the blank run if and only if a counterexample exists. Equivalently, it suffices to see **M at times $t$ and $t+2$** for some $t$. The second test checks both possible starting parities. These are external observations of the same machine.

[GoldbachMonitor.lean](GoldbachMonitor.lean) proves both criteria in `GoldbachBounce.IntegerTape.Monitor` (`motion_iff`, `state_iff`). The local statements `lrl_iff` and `mm_iff` apply on any tape. The two windows identify the B and M phases of the cycle respectively. In the isolated $9+2$ test, `LRL` starts at time 2,012. The states at 2,013 and 2,015 are both M.

All four two-move words occur within the first 11 moves from blank. All seven three-move words other than `LRL` occur within the first 161, including `RLR` at time 158 (`short`, `ordinary`, `complete`). Thus a fixed, contiguous direction window of one or two moves cannot single out the failure signal by its occurrence alone. This restriction concerns this table and this type of observer. Run `python -B -m unittest -v test_monitor` to check [the examples](test_monitor.py).

## The range of the head and exact transition counts

For any even $n\ge4$, a visit to coordinate **$n+4$** certifies that every even number from 4 through $n$ has a prime pair. The converse holds, and $n+5$ alone works too. The set of coordinates ever visited equals $[-2,N+3]$ exactly when $N$ is the least even counterexample. See [`threshold_even` and `range_iff`](RangeVerification.lean).

The [clock proof](GoldbachClock.lean) gives the number of transitions between scheduled checkpoints. [`first_two`](GoldbachFirst.lean) determines the first visits to the next two cells. For 12 the head first reaches coordinates 16 and 17 at times 2,508 and 2,509, before entering $C(12,2)$ at 2,560. [`example12`](RangeVerification.lean) verifies these three times in Lean.

[Two independent Python calculations](clock.md) agree on **741,833,434,435,648,433,726,360 transitions** to start testing 1,000,000. This is a numerical cross-check of the formulas through the completed even sums up to 999,998. Lean proves the general formulas. The million case was computed separately.

## One observation at a fixed time

**The blank run reaches state M at absolute coordinate 1 at some time if and only if a counterexample exists.** The observer needs just the state and position. The machine has no instruction for inspecting coordinates.

To check **only the even sums from 4 through an even $n\ge4$**, sample once after $2\lfloor(n+3)^5/192\rfloor+1$ transitions or at any later odd time. A counterexample in that interval exists exactly when **the state is M, the head is at 1 and cell $n+3$ is 0**. The extra bit excludes failures above $n$. At $n=12$ the sample is at time 7,911. Cell 15 is 0, but the state is L at coordinate 3, so the interval passes.

See [the derivation and examples](readout.md), [time bounds](GoldbachBounds.lean) and [the Lean theorems](GoldbachReadout.lean) `alarm_iff`, `one_bit` and `through`. Each interval has its own finite sampling time. The full conjecture remains open.

## How quickly can the head reach new cells?

For every fixed natural number $c$ and all sufficiently large even $n$, **any visit to $n+4$ or $n+5$ takes more than $cn^4$ transitions**. A target can also be unreachable. If all stages pass, the first visit times have a lower bound of $\Omega(n^4\log n\log\log n)$ and a quintic upper bound. In either case the greatest distance from the origin reached before time $t$ is $o(t^{1/4})$.

These bounds concern this table's physical head movements. The [proof guide](density.md) explains how [prime counts](GoldbachPrimeCount.lean) give [integer lower bounds](GoldbachDensity.lean). The theorem [`first_window`](DensityVerification.lean) combines them with the sampling deadline to bound the first visit from both sides when every even sum through $n$ passes.

## Reproduce

With [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer, run the following from the repository root. The Lean and Python checks are independent. Each uses only its standard library.

```sh
lake build
python -B -m unittest -v
python -B simulate.py 14 --limit 2560
python -B simulate.py --pair 9 2 --limit 2012
python -B goldbach_readout.py 12
python -B prefix.py
```

The [toolchain](lean-toolchain) pins Lean 4.36.0. The build treats warnings as errors and prints the axiom dependencies of the main results. Their combined list is `propext`, `Classical.choice` and `Quot.sound`. The entire core argument can also be checked with `lean -DwarningAsError=true GoldbachBounce.lean`. The second file, [Verification.lean](Verification.lean), gives the explicit even-number formulation and proves how to recover the least counterexample.

The tests compare every instruction in both Lean encodings, the JSON data and both READMEs. They also exercise all 380 inputs with $1\le p\le20$ and $2\le q\le20$ against an independent primality test. The simulator has no primality oracle.

### One continuous run

The target tells the observer when to stop printing, on **entry** to the requested sum. The machine never sees a target or a step budget. A timeout is inconclusive.

| Transitions | Split | Observation |
| ---: | --- | --- |
| 30 | 2 + 2 | First checkpoint, head back at 0 |
| 82 | 4 + 2 | Begin 6 |
| 138 | 3 + 3 | Prime pair for 6 |
| 242 | 6 + 2 | Begin 8 |
| 1,150 | 10 + 2 | Begin 12 |
| 2,062 | 7 + 5 | Prime pair for 12 |
| 2,560 | 12 + 2 | Begin 14 |
| 15,270,038 | 98 + 2 | Begin 100, reproducible with `python -B simulate.py 100` |

### Testing the failure branch

`--pair 9 2` sets up a **separate diagnostic input** with sum 11. The only possible even prime is 2, and 9 is composite. The run reaches $1+10$ at step 2,010 and the cycle at 2,012. The right block contains eleven ones. This odd input makes the failure branch easy to reproduce. An isolated pair can also skip valid earlier splits, so the global interpretation of a signal requires the stated blank start.

## Transition table and proof guide

Rows are in order A through R. Each gives the instructions for reading 0 and 1, in that order. For example, `0LM` writes 0, moves one cell left and enters M.

```text
1RK1RA_0LM0RB_1LP1RC_0RO1LQ_1RI1RB_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LP0RC_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RE_1LP0LR_0LD1LQ_1LD1LR
```

Write $C(p,q)$ for O on the first cell of $1^{p+1}0\,1^{q+1}$ surrounded by zeros. At the start, R writes a 1 and D returns the head to it. O sends the head to E, which sees a zero in the blank start and a one in a normal pair. After seven transitions the tape reads `11011[D0]`. Ordinary reset and shift operations then reach $C(2,2)$ at step 30. The Lean theorem `boot` checks this computation in the kernel.

| Input | Reached in finitely many transitions |
| --- | --- |
| $p,q\ge2$ and both prime | $C(p+q,2)$ |
| $p,q\ge2$ and either composite | $C(p-1,q+1)$ |
| $p=1$ | B on the separating zero after two transitions |

1. **Trial division.** For $n=e+t+2$ and trial divisor $d=e+1$, the mark ends at $t\bmod d$. It is at $e$ precisely when $d$ divides $n$. The theorems `manyPass`, `divides`, `trials` and `check` establish this for arbitrary lengths.
2. **Enumerating splits.** The proof of `testPair` uses `advance` and `reset`. Starting at $C(n-2,2)$, failures move the separator left, testing every possible split until a prime pair is found or the left addend reaches one. Success starts the next even sum. Theorems `search` and `stageStep` prove this for every stage.
3. **Recognizing failure.** At $C(1,n-1)$ two transitions lead to `11[B0]` followed by $n$ ones. The instructions `B0 → 0LM` and `M1 → 1RB` leave both cells unchanged and restore the full configuration. Looking at the left neighbor is an external diagnostic. The machine itself reads the two cells on successive steps.
4. **Excluding other repeats when $G$ holds.** Every stage is then reached, producing arbitrarily long blocks of ones. A deterministic run with a repeated configuration visits only finitely many distinct configurations. Each has finite support, ruling out arbitrarily long blocks. Theorems `run_embed` and `track_config` connect the two-list proof to the integer-coordinate tape.
5. **Reading the least failure.** `reach_before` reaches the first failed stage, `walk_failure` tracks the conserved sum, and `same_signal` proves that every visit to the signal has exactly the same configuration. The decoding in `reports_iff` follows.

## Limits on changing the table

`noSpare` and `haltOnlyEdits` prove that all 36 entries execute in the first 161 transitions. Deleting any nonempty selection of entries, with everything else unchanged, makes the machine stop during that prefix. The isolated instructions B0 and M1 already occur normally at times 33 and 160.

A separate [exhaustive Python search](prefix.py) allows arbitrary transition changes and arbitrary internal state assignments, subject only to reproducing a prefix of **written bits and head directions** from blank with at most 18 states. Reserving an undefined instruction on read 0 allows at most 161 matching steps. Reserving one on read 1 allows at most 276. The program supplies witnesses for both limits.

The search groups time indices by state. Two grouped steps with the same read bit must agree on the write bit and direction, and their successors must share a state when both are constrained. Each branch merges a step with a compatible member of a pairwise incompatible set, or keeps it distinct from all of them. The tests cross-check the algorithm against direct enumeration on all two-state, five-step traces. **These two numerical bounds are computational results outside Lean.** They apply only to the specified prefixes. A machine with a different trajectory remains possible.

### What the matching prefix determines

Up to renaming, [the Python search](goldbach_redirect.py) finds exactly **seven** tables matching through move 277. All seven match through 312 and use all 36 instructions. Exactly **three** also match move 313. They are the original and the two tables redirecting either J0 or P0 to C.

[Lean proves](GoldbachRedirect.lean) that those three have the same head position and entire tape at every time. The [cross-checks](ControlVerification.lean) distinguish their state sequences and replay a fourth table that first differs on move 313. The exhaustive counts come from Python. See [the classification and its scope](redirect.md).

## A 17-state derivative with one mark

On the original blank run, [E reads 0 exactly once](GoldbachMerge.lean), at time 3. Since E1 and M1 agree, the search can share their state after startup. The [17-state derivative](seventeen.md) starts in **H at coordinate 0 with a single 1 at −7**. At time 430 it reaches the original machine's time-558 checkpoint shifted eight cells left. [Lean proves](GoldbachSeventeen.lean) that this marked run repeats a full configuration exactly when a counterexample exists. All 34 instructions are defined.

The [readout proof](SeventeenVerification.lean) detects failure by B reading 0 at −6 and decodes the least failure from the block starting at −5. M at −7 would also occur during normal startup. On an all-zero tape, every possible start state of this particular 17-state table leads either to a cycle or to permanent leftward motion.

## Appendix · A separate 19-state halting control

Redirect B0 to a new state S. Keep F0 targeting M, copy M0 into S0 and leave S1 undefined. The resulting **19-state** machine halts exactly when the original 18-state machine repeats a complete configuration. The [proof](GoldbachSplit.lean) and [reproduction guide](split.md) show the stopping time and how the final tape records the least counterexample. The original 18-state table remains total.

## Background

[STARDUSTLC666's earlier 18-state blank-tape construction][Motion] already establishes a Goldbach criterion based on repeated configurations. Its [`full_equivalence`][Motion-tape] proves that the strong Goldbach conjecture holds exactly when the state and the entire head-relative tape never repeat. The same file relates the checkpoint with left addend 1 to the first counterexample. [`direct_return`][Motion-trigger] gives the exact condition for equal configurations at times $i<j$. The difference $j-i$ must be even, and at some time before $i$ the machine must be in O with `110` starting at the head. Together these conditions suffice.

The [earlier table][Motion-base] starts with `R0 → 1RE`, reaches $C(2,2)$ in 26 steps and cycles on F0 and M1. [This table](machine.json) starts with `R0 → 1LD`, reaches $C(2,2)$ in 30 steps and cycles on B0 and M1. Our definition of equality includes the absolute head coordinate. We claim neither priority for the cycle criterion nor minimality of 18 states.

This construction follows the [18-state one-mark machine][Mark] and the related short-block trial division experiments. The earlier machine starts with a single 1 at coordinate −8 and halts exactly on failure. Here the empty tape and the cycle signal are built into a different table. The design draws on [Cryptids Core12][Core12], [STARDUSTLC666's F12 pair rules][F12] and [pacholigoooo's JQuick table][JQuick]. The proofs import none of these projects.

[Mark]: https://github.com/skayla2007/goldbach-18-one-mark/tree/d213786442300445db2086620d0ac983001b5814
[Core12]: https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Core12.lean
[F12]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/f7862897a0b2c1575cf938e3a9a3ff26889b6280/lean/F12PairRules18.lean
[JQuick]: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20559332
[Motion]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/README.md
[Motion-base]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/Base.lean
[Motion-tape]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/Tape.lean
[Motion-trigger]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/DirectTrigger.lean
