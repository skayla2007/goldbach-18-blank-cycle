# Appendix · A separate 19-state halting machine

[中文说明](goldbach_split.md) · [Lean proof](GoldbachSplit.lean) · [Cross-checks](ControlVerification.lean) · [Simulator](goldbach_split.py) · [Original 18-state machine](README.md)

**This appendix uses 19 working states.** The new machine follows the original blank run up to the first cycle signal, then takes one more transition and stops in S reading 1. This gives a direct connection between the two tables. We make no claim of priority for a 19-state construction or of state minimality. The [prefix classification](redirect.md) only concerns machines reproducing the specified actions.

## The changes

Start in R at coordinate 0 on a two-way infinite all-zero tape. The only instructions entering M on the original table are B0 and F0. Redirect B0 to a new state S, leaving F0 alone.

| State and read bit | 18-state cycle machine | 19-state halting machine |
|---|---|---|
| B0 | 0LM | 0LS |
| F0 | 1LM | 1LM |
| M0, M1 | 0LG, 1RB | 0LG, 1RB |
| S0, S1 | No state S | 0LG, halt |

Every other instruction stays the same. The 19 rows below run from A through S. Each pair lists the read-0 instruction first. The sole undefined instruction is S1, written `---`. Only defined transitions count toward the running time.

```text
1RK1RA_0LS0RB_1LP1RC_0RO1LQ_1RI1RB_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LP0RC_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RE_1LP0LR_0LD1LQ_1LD1LR_0LG---
```

## Verification

The theorems are in `GoldbachBounce.Split`. Lean represents S by `none` in `Option State`. An undefined instruction is a separate `none` in `Option Command`. The auxiliary total trajectory `path` is used in the proof. The definition of halting uses the actual partial run `run`.

- `projection`, `tracks` and `agree` map S back to M. The tape and absolute head position agree at every step up to and including the stopping configuration.
- `local_iff` shows that the next configuration has S reading 1 exactly when the current configuration has B reading 0 with a 1 immediately to the left. The ordinary F0 to M1 path remains legal.
- `avoids` and `exact_stop` show that a scheduled checkpoint $C(1,q)$ at time $t$ gives a stop exactly at $t+3$. An earlier failure signal would have prevented this checkpoint.
- `halts_iff` proves that the 19-state machine halts if and only if there is a counterexample to strong Goldbach. By `report` and `readout`, the least failure $N=2k+4$ leaves S at coordinate 1, with ones at 0, 1 and 3 through $N+2$, and zeros everywhere else.

The [cross-checks](ControlVerification.lean) prove that S1 is the sole undefined instruction (`only_halt`), that the actual runs agree up to the stop (`same_until_stop`), and that the 19-state machine halts if and only if the 18-state machine repeats a complete configuration (`halt_iff_repeat`). For every natural number $n$, `stops_with_iff` states that halting with the prescribed right block of length $n$ is equivalent to $n$ being the least even counterexample.

If the stop occurs at time $T$, then

$$
198+2(k+1)^4+12(k+1)^3+40(k+1)^2+102(k+1)
\;\le\;6T,\qquad T\le 2\lfloor(N+3)^5/192\rfloor+1.
$$

Suppose an **independent proof** bounds the number of defined transitions by $b$ in the event of halting. An applicable upper bound on $BB(19)$ would suffice. Choose the least $m\ge2$ satisfying $198+2m^4+12m^3+40m^2+102m>6b$. The theorem `enough` then reduces the conjecture to the even integers from 4 through $2m$, since any greater least failure would force the machine to exceed the bound. The theorem `enough_density` gives a second conditional cutoff using the [prime-counting lower bound](density.md). This work supplies no usable upper bound on $BB(19)$.

## Reproduce

```sh
lake build ControlVerification
python -B goldbach_split.py 14
python -B goldbach_split.py --pair 9 2
python -B goldbach_split.py --bound 1000000000000000000000000
python -B -m unittest -v test_goldbach_split
```

The first Python command observes the blank run until $C(12,2)$ at time 2,560. The machine keeps running there. The isolated diagnostic `--pair 9 2` reaches S1 at time 2,013. Its odd sum 11 is outside the blank search. The option `--bound` uses a **hypothetical** bound of $10^{24}$ to obtain a conditional cutoff of 2,632,146. That example gives no justification for stopping verification there.

Run the commands from the repository root. The Lean 4.36 proofs and Python 3.10+ tests can be checked independently.
