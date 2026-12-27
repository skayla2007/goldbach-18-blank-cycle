# How the first 313 moves determine all later actions

[中文说明](goldbach_redirect.md) · [Finite search](goldbach_redirect.py) · [All-time proof](GoldbachRedirect.lean) · [Cross-checks](ControlVerification.lean) · [Original machine](README.md)

Consider deterministic machines with at most 18 working states and two symbols, starting at coordinate 0 on a two-way infinite blank tape. Each defined instruction writes a bit and moves one cell left or right. Compare the written bits and directions, starting with move 1. State names are hidden. Count tables up to renaming by first appearance on the run.

| Moves matching the original | Distinct tables | Consequence |
|---|---:|---|
| 277 through 312 | 7 | All 36 instructions are used in each table |
| 313 or more | 3 | The entire tape and absolute head position agree at every time |

**313 is the shortest prefix forcing all later actions to agree.** The other four tables match through move 312. At move 313 all seven tables read 1. The three survivors write 0 and move right. Of the other four, three write 1 and move right and one writes 0 and moves left. The Lean kernel independently checks one full table with its first mismatch at move 313 in [`Witness.diverges`](ControlVerification.lean). That example alone establishes that 312 moves do not suffice.

The separate [prefix search](prefix.py) shows that reserving an undefined instruction on read 0 permits at most 161 matching moves, or 276 on read 1. A reserved entry need not cause a halt on the next move.

## Counting the seven tables

The blank tape and the earlier actions fix the read bit at each time. Assign at most 18 colors to the 277 time indices. Two indices of the same color and read bit must have the same output. Their successors must have the same color whenever both successors are included in the prefix. Propagating these conditions backwards gives the initial incompatibilities.

The search keeps three sets of classes, for read 0, read 1 and all indices. In each set a clique consists of pairwise incompatible classes. A branch takes a class outside a clique and tries merging it with each compatible member, propagating all forced successor merges. A final branch keeps it distinct from every member and adds it to the clique. A clique larger than 18 rules out a branch. This covers all assignments without fixing internal state names or the initial state's name.

Once at most 18 classes remain, the program checks that there are exactly 18, no two can merge and the first 276 actions already specify all 36 instructions including successor states. It raises an error if a check fails. There is no free choice after the final observed move. Independent replay at each leaf yields exactly seven tables. Running these seven through step 313 leaves three.

**Python performs the exhaustive classification and obtains the counts 7 and 3.** The program prints each table in canonical order, starting in A. The [tests](test_goldbach_redirect.py) repeat the classification directly for lengths 312 and 313 and compare the head and tape of each candidate with the original. The Lean proofs below are independent of completeness of the enumeration.

## Why the three survivors agree forever

Return to the original state names A through R, starting in R. The survivors are the original table, the table changing just J0 from `0LP` to `0LC`, and the table changing just P0 from `1LP` to `1LC`. Each change is applied separately.

On the original blank run, J0 has a 0 to the left and C0 has a 1 to the left. At P0 both neighboring bits agree. During a reset, J0, P0, P0 and P1 occur in order. The two P0 positions have right neighbors 0 then 1. Redirecting J0 replaces the first P0 by C0. Redirecting P0 replaces the second. C0 and P0 both write 1 and move left, so the original trajectory resumes on the next step.

In [GoldbachRedirect.lean](GoldbachRedirect.lean), `reachable` proves the local conditions at every time, including a possible failure cycle. Then `transfer` checks one step and `identical` proves agreement by induction. Neighboring bits appear only in the proof relating states. Each machine reads just the current cell. This proof makes no assumption about whether strong Goldbach holds.

The [cross-checks](ControlVerification.lean) state equality of the whole tape and head position directly in `Redirect.same_tape`. At times 10, 11 and 24 the state triples are `PPC`, `CPC` and `PCC`, respectively. The equal pair of times differs among the three. A renaming preserves equality, so no two tables are related by renaming. See `Redirect.samples` and `Redirect.distinct`.

## Reproduce and scope

```sh
python -B goldbach_redirect.py
python -B -m unittest -v test_goldbach_redirect
lake build ControlVerification
```

The enumeration uses Python 3.10+ and its standard library. The Lean 4.36 checks use the reset conditions in [GoldbachClock.lean](GoldbachClock.lean) and the existing [readout proof](GoldbachReadout.lean). They can be run independently of Python or any SAT solver.

The classification excludes matching this long action prefix and then halting with at most 18 working states. Other encodings or early changes of action remain possible. This supplies no state lower bound for arbitrary Goldbach halting reductions. See the [separate 19-state control](split.md).
