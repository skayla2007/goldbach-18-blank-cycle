"""Exact prefix bound for machines matching GoldbachBounce's writes and moves.

A read bit follows from the blank tape and earlier moves and writes. A color
at time i specifies the internal state before the i-th action. On equal reads,
equal colors force equal outputs AND equal next colors. We keep a partition
of time indices, plus inequalities between different parts. No state names
or choice of start state are hard-coded in the upper-bound search.
"""

from dataclasses import dataclass

from simulate import SPEC

STATES = "ABCDEFGHIJKLMNOPQR"

# Witnesses returned by a separate SAT model, starting in R.
WITNESS = {
    0: (
        '1RK1RA 0LM0RB 1LM1RC 0RO1LQ 1RI1RB 1LC0RC 1LG0LP ---1RL 0RA1RJ '
        '0LF0RL 1RD1RN 1RF1RC 0LG0LR 0RB0RN 0RJ1RE 1LP1LI 0LD1LQ 1LD1LR'
    ),
    1: (
        '1RK1RA 0LM0RB 1LM1RC 0RO1LQ 1RI1RB 1LE0RC 1LG0LH 1LH1LI 0RA1RJ '
        '0LP0RL 1RD1RN 1RF1RC 0LG0LR 0RB0RN 0RJ1RE 1LC--- 0LD1LQ 1LD1LR'
    ),
}
LIMITS = {0: 161, 1: 276}


def trace(rows, length, start='R'):
    """Replay a table from blank and record reads, writes and directions."""
    state, head, ones = start, 0, set()
    for _ in range(length):
        bit = int(head in ones)
        op = rows[state][bit]
        if op == '---':
            break
        yield bit, op[:2]
        (ones.add if op[0] == '1' else ones.discard)(head)
        head += 1 if op[1] == 'R' else -1
        state = op[2]


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def greedy_clique(candidates, conflict):
    """Mutually incompatible time slots give a cheap lower bound."""
    used = 0
    while candidates:
        best = max(indices(candidates), key=lambda x: (conflict[x] & candidates).bit_count())
        used |= 1 << best
        candidates &= conflict[best]
    return used


@dataclass
class Partition:
    root: list[int]
    conflict: list[int]
    # Each class stores at most one required successor for each read symbol.
    targets: list[tuple[int, int]]
    # Three sets of representatives, reading 0, reading 1 and all.
    active: list[int]
    # Each set below is a clique in the current conflict graph.
    clique: list[int]

    @classmethod
    def initial(cls, path):
        n = len(path)
        conflict = [0] * (n+1)
        targets = [(-1, -1)] * n
        active = [0, 0, (1 << n)-1]
        for i in reversed(range(n)):
            read, action = path[i]
            if i+1 < n:
                targets[i] = (i+1, -1) if read == 0 else (-1, i+1)
            for j in indices(active[read]):
                if path[j][1] != action or conflict[i+1] & (1 << (j+1)):
                    conflict[i] |= 1 << j
                    conflict[j] |= 1 << i
            active[read] |= 1 << i
        return cls(list(range(n)), conflict, targets, active,
                   [greedy_clique(group, conflict) for group in active])

    def fork(self):
        return Partition(self.root.copy(), self.conflict.copy(), self.targets.copy(),
                         self.active.copy(), self.clique.copy())

    def representative(self, i):
        while self.root[i] != i:
            i = self.root[i]
        return i

    def join(self, x, y):
        """Merge two colors, enforcing the successor condition to closure."""
        todo = [(x, y)]
        while todo:
            a, b = map(self.representative, todo.pop())
            if a == b:
                continue
            if self.conflict[a] & (1 << b):
                return False
            self.root[b] = a
            aa, bb = 1 << a, 1 << b
            for group in (self.active, self.clique):
                for k, slots in enumerate(group):
                    if slots & bb:
                        group[k] = (slots ^ bb) | aa
            for v in indices(self.conflict[b] & self.active[2] & ~self.conflict[a]):
                self.conflict[v] |= aa
            self.conflict[a] |= self.conflict[b]
            left, right = self.targets[a], self.targets[b]
            self.targets[a] = (max(left[0], right[0]), max(left[1], right[1]))
            for p, q in zip(left, right):
                if p >= 0 and q >= 0:
                    todo.append((p, q))
        return True

    def solve(self, caps):
        """Branch on all possible identifications with one clique, or none."""
        while True:
            chosen, kind, options, score = None, None, None, None
            for k, cap in enumerate(caps):
                free = cap - self.clique[k].bit_count()
                if free < 0:
                    return False
                if self.active[k].bit_count() <= cap:
                    continue
                for u in indices(self.active[k] & ~self.clique[k]):
                    possible = self.clique[k] & ~self.conflict[u]
                    if not possible and not free:
                        return False
                    rank = (possible.bit_count()+2*free if possible else -1,
                            -(self.conflict[u] & self.active[2]).bit_count())
                    if score is None or rank < score:
                        chosen, kind, options, score = u, k, possible, rank
            if chosen is None:
                return True
            # If a branch fails, subsequent branches may safely exclude it.
            for v in indices(options):
                child = self.fork()
                if child.join(v, chosen) and child.solve(caps):
                    return True
                self.conflict[v] |= 1 << chosen
                self.conflict[chosen] |= 1 << v
            if self.clique[kind].bit_count() >= caps[kind]:
                return False
            # It can still be distinct from every member of that clique.
            self.clique[kind] |= 1 << chosen


def feasible(path, symbol, states=18):
    """Reserve at least one unused transition on the specified symbol."""
    if symbol not in (0, 1) or states < 1:
        raise ValueError('expected binary symbol and positive state count')
    caps = [states, states, states]
    caps[symbol] -= 1
    return Partition.initial(path).solve(caps)


def verify(symbol):
    length = LIMITS[symbol]
    expected = list(trace(SPEC['rows'], length+1))
    table = {s: [row[:3], row[3:]]
             for s, row in zip(STATES, WITNESS[symbol].split(), strict=True)}
    actual = list(trace(table, length+1))
    if '---' not in (table[state][symbol] for state in STATES):
        raise AssertionError('witness has no reserved halt')
    if actual[:length] != expected[:length] or actual == expected:
        raise AssertionError('invalid lower-bound witness')
    if not feasible(expected[:length], symbol) or feasible(expected, symbol):
        raise AssertionError('upper-bound search disagrees with claimed threshold')
    return length


if __name__ == '__main__':
    for bit in (0, 1):
        print(f'Reserved halt on {bit}, longest matching prefix = {verify(bit)}')
