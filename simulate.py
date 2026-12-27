"""Observe the 18-state Goldbach machine, executing one transition per step."""

import argparse
from dataclasses import dataclass, field
import json
from pathlib import Path
from typing import Iterator, Literal

SPEC = json.loads(Path(__file__).with_name("machine.json").read_text(encoding="utf-8"))
TABLE = {
    (state, bit): (int(op[0]), {"L": -1, "R": 1}[op[1]], op[2])
    for state, row in SPEC["rows"].items()
    for bit, op in enumerate(row)
}

Point = tuple[int, int] | Literal["cycle"]


@dataclass
class Machine:
    state: str = SPEC["start_state"]
    head: int = SPEC["head"]
    ones: set[int] = field(default_factory=lambda: set(SPEC["ones"]))
    steps: int = 0

    def step(self) -> None:
        """Read and write only the current cell, move one square, update the state."""
        write, delta, self.state = TABLE[self.state, self.head in self.ones]
        if write:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += delta
        self.steps += 1

    def configuration(self) -> tuple[str, int, frozenset[int]]:
        """Full, immutable snapshot, including the absolute head position."""
        return self.state, self.head, frozenset(self.ones)

    @classmethod
    def at_pair(cls, p: int, q: int) -> "Machine":
        """Create an isolated diagnostic input, separate from the blank run."""
        if p < 1 or q < 2:
            raise ValueError("expected p >= 1 and q >= 2")
        return cls("O", 0, set(range(p + q + 3)) - {p + 1})


def event(machine: Machine) -> bool:
    """A read-only observer for the exact B0, M1 two-step cycle."""
    return (machine.state == "B" and machine.head not in machine.ones
            and machine.head - 1 in machine.ones)


def report(machine: Machine) -> int | None:
    """Decode the unary right block at the signal. The theorem assumes a blank start."""
    if not event(machine):
        return None
    n = 0
    while machine.head + 1 + n in machine.ones:
        n += 1
    if any(i > machine.head + n for i in machine.ones):
        return None
    return n


def checkpoint(machine: Machine) -> tuple[int, int] | None:
    """Look for O on the first of two runs of ones separated by one zero."""
    if (machine.state != "O" or machine.head not in machine.ones
            or machine.head != min(machine.ones)):
        return None
    rightmost = max(machine.ones)
    if rightmost - machine.head != len(machine.ones):
        return None
    gap = machine.head + 1
    while gap in machine.ones:
        gap += 1
    p, q = gap - machine.head - 1, rightmost - gap - 1
    return (p, q) if p >= 1 and q >= 2 else None


def observe(machine: Machine, budget: int) -> Iterator[tuple[int, Point]]:
    """Watch a continuous run. Only the observer stops at the cycle signal."""
    if budget < 0:
        raise ValueError("expected a nonnegative step budget")
    for t in range(budget + 1):
        if event(machine):
            yield machine.steps, "cycle"
            return
        if point := checkpoint(machine):
            yield machine.steps, point
        if t < budget:
            machine.step()
    raise TimeoutError(f"observation limit reached after {machine.steps} transitions")


def replay(target: int = 20, limit: int = 20_000_000, *,
           machine: Machine | None = None) -> Iterator[tuple[int, Point]]:
    """Watch the all-zero start up to entry to a target sum or a cycle."""
    if target < 4 or target % 2:
        raise ValueError("target must be even and >= 4")
    if machine is None:
        machine = Machine()
    elif machine != Machine():
        raise ValueError("expected the blank initial configuration")
    for t, point in observe(machine, limit):
        yield t, point
        if point == "cycle" or sum(point) >= target:
            return


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("target", type=int, nargs="?", default=20,
                      help="stop observing on entry to this even sum (default 20)")
    mode.add_argument("--pair", type=int, nargs=2, metavar=("P", "Q"),
                      help="start at an isolated pair until a cycle or a larger sum")
    parser.add_argument("--limit", type=int, default=20_000_000,
                        help="observation budget in transitions (default 20000000)")
    args = parser.parse_args()
    try:
        if args.pair:
            machine = Machine.at_pair(*args.pair)
            stream = observe(machine, args.limit)
            print("Diagnostic input in O, separate from the blank run.")
        else:
            machine = Machine()
            stream = replay(args.target, args.limit, machine=machine)
            print("Blank tape, state R, head at 0.")
        for t, point in stream:
            if point == "cycle":
                print(f"{t:>10}   B0 M1 cycle (machine keeps running)")
                label = "Isolated right block length" if args.pair else "Least counterexample"
                print(f"{label} = {report(machine)}")
            else:
                p, q = point
                print(f"{t:>10}   {p:>4} + {q:<4} = {p+q}")
                if args.pair and p + q > sum(args.pair):
                    break
    except (TimeoutError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
