"""Run a supplied instruction table on the same integer tape as simulate.py."""

from collections.abc import Mapping, Sequence

from dataclasses import dataclass, field

from simulate import Machine, SPEC

Rows = Mapping[str, Sequence[str]]


@dataclass
class ControlMachine(Machine):
    """A partial table with two entries per row. '---' means no transition."""

    rows: Rows = field(default_factory=lambda: SPEC['rows'], kw_only=True)

    @classmethod
    def at_pair(cls, p: int, q: int, *, rows: Rows | None = None) -> "ControlMachine":
        m = super().at_pair(p, q)
        if rows is not None:
            m.rows = rows
        return m

    @property
    def instruction(self) -> str:
        return self.rows[self.state][int(self.head in self.ones)]

    @property
    def halted(self) -> bool:
        return self.instruction == '---'

    def step(self) -> None:
        op = self.instruction
        if op == '---':
            return
        write, move, self.state = op
        (self.ones.add if write == '1' else self.ones.discard)(self.head)
        self.head += {'L': -1, 'R': 1}[move]
        self.steps += 1
