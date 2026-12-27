"""All minimal controls matching a fixed prefix of the blank Bounce run.

See goldbach_redirect.md for the exact assumptions. The enumeration is finite
and uses no SAT solver. GoldbachRedirect.lean handles the separate infinite
trajectory statement for the three surviving controls.
"""
from control import ControlMachine
from prefix import Partition, STATES, indices, trace
from simulate import SPEC

BASE = SPEC['rows']


def alternatives():
    return (BASE, BASE | {'J': ['0LC', BASE['J'][1]]},
            BASE | {'P': ['1LC', BASE['P'][1]]})


def new_name(names, state):
    if state not in names:
        names[state] = STATES[len(names)]
    return names[state]


def canonical(table, n, start='R'):
    """Use the order of first encounter of the internal states."""
    m = ControlMachine(state=start, rows=table)
    names = {}
    for _ in range(n):
        new_name(names, m.state)
        if m.halted:
            raise ValueError('machine halted in the requested prefix')
        m.step()
    if len(names) != 18:
        raise ValueError('expected all states to occur')
    return ' '.join(''.join(op[:2] + names[op[2]] for op in table[s]) for s in names)


def unpack(code):
    return {s: [row[:3], row[3:]] for s, row in zip(STATES, code.split(), strict=True)}


def branches(p, states):
    """Split on one time not in a current clique, trying every option."""
    while True:
        best = None
        choice = None
        for k in range(3):
            free = states - p.clique[k].bit_count()
            if free < 0:
                return
            if p.active[k].bit_count() <= states:
                continue
            for u in indices(p.active[k] & ~p.clique[k]):
                opts = p.clique[k] & ~p.conflict[u]
                if not opts and not free:
                    return
                rank = (opts.bit_count()+3*free if opts else -1,
                        -(p.conflict[u] & p.active[2]).bit_count())
                if best is None or rank < best:
                    best, choice = rank, (k, u, opts)
        if choice is None:
            yield p
            return
        k, u, opts = choice
        for v in indices(opts):
            child = p.fork()
            if child.join(v, u):
                yield from branches(child, states)
            p.conflict[v] |= 1 << u
            p.conflict[u] |= 1 << v
        if p.clique[k].bit_count() == states:
            return
        p.clique[k] |= 1 << u


def complete(p, path):
    """Extract all 36 rules using the specified successor of each time but the last.

    A leaf with 18 classes may still admit further identifications. Requiring
    both symbols to occur in all 18 classes is not by itself enough to rule
    them out. We also verify that no two classes can be merged.
    """
    reps = list(indices(p.active[2]))
    if len(reps) != 18:
        raise AssertionError('leaf leaves an unassigned state')
    for j, a in enumerate(reps):
        for b in reps[:j]:
            if p.fork().join(a, b):
                raise AssertionError('unresolved identification at a leaf')
    names = {}
    colors = [new_name(names, p.representative(j)) for j in range(len(path))]
    rules = {}
    for j, (read, out) in enumerate(path[:-1]):
        key, rule = (colors[j], read), out + colors[j+1]
        if rules.setdefault(key, rule) != rule:
            raise AssertionError('conflicting instructions')
    if len(rules) != 36:
        raise AssertionError('terminal successor or another cell is unspecified')
    table = {s: [rules[s, 0], rules[s, 1]] for s in STATES}
    if list(trace(table, len(path), 'A')) != path:
        raise AssertionError('invalid leaf, failed independent replay')
    return canonical(table, len(path), 'A')


def classify(n):
    if n < 277:
        raise ValueError('classification requires a prefix of at least 277 actions')
    path = list(trace(BASE, n))
    return {complete(p, path) for p in branches(Partition.initial(path), 18)}


def verify():
    tables = classify(277)
    if len(tables) != 7:
        raise AssertionError('expected seven reachable tables')
    path = list(trace(BASE, 313))
    if not all(list(trace(unpack(c), 312, 'A')) == path[:312] for c in tables):
        raise AssertionError('early divergence')
    forever = {c for c in tables if list(trace(unpack(c), 313, 'A')) == path}
    target = {canonical(t, 313) for t in alternatives()}
    if forever != target or len(target) != 3:
        raise AssertionError('unexpected surviving controls')
    return tables, forever


if __name__ == '__main__':
    whole, keep = verify()
    print('Prefix length 277 to 312 inclusive. All seven controls start in A.')
    for code in sorted(whole):
        print('same forever' if code in keep else 'diverges 313', code)
