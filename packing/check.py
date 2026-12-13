"""Read actual binary-tree rows. Reduce only a selected saturated prefix.

Run python3 -B packing/check.py from the repository root, Python 3.10+.
Assertions are part of the checks. Hitting a step limit is a test failure.
"""
from collections import Counter
from compiler import B, E, F, I, J, K, N, O, P, U, V, Z, app, lookup, table

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mark(t):
    if isinstance(t, str):
        return "!" + t
    return mark(t[0]), mark(t[1])


def leaves(t):
    if isinstance(t, str):
        return Counter([t])
    return leaves(t[0]) + leaves(t[1])


def naked(t):
    if t == (B, K):
        return 0
    if isinstance(t, str):
        return int(t == B)
    return naked(t[0]) + naked(t[1])


def bind(t, slots):
    # Share closed subtrees as immutable data. Each contraction still
    # chooses a single occurrence and rebuilds its own path to the root.
    if isinstance(t, str):
        return (lambda xs: xs[slots.index(t)]) if t in slots else None
    f, a = t
    left, right = bind(f, slots), bind(a, slots)
    if left is None and right is None:
        return None
    return lambda xs: (f if left is None else left(xs), a if right is None else right(xs))


class Rules:
    def __init__(self, program):
        rows = table(program)
        assert set(rows) == set("BKEU")
        self.steps = 0
        self.entries = {}
        for head, (arity, size) in zip("BKEU", [(1, 0), (2, 1), (2, 6), (5, 2)]):
            slots, bodies = rows[head]
            assert len(set(slots)) == len(slots) == arity and len(bodies) == size
            assert set(slots).isdisjoint(rows)
            for j, body in enumerate(bodies):
                counts = leaves(body)
                assert set(counts) <= set(slots) | set(rows)
                assert all(counts[x] <= 1 for x in slots)
                assert naked(body) == int((head, j) == (E, 0))
                self.entries[head, j] = arity, bind(body, slots)
        self.choice = lookup(0, len(program) + 1)

    def head(self, term, branch=0, start=False):
        spine = []
        while isinstance(term, tuple):
            term, arg = term
            spine.append(arg)
        arity, apply = self.entries[term, branch]
        assert len(spine) >= arity, (term, len(spine), arity)
        if start and term == U and app(U, *reversed(spine[-arity:])) == self.choice:
            arity, apply = self.entries[U, 1]
        self.steps += 1
        if self.steps > 100_000:
            raise AssertionError("replay limit")
        result = apply([spine.pop() for _ in range(arity)])
        while spine:
            result = result, spine.pop()
        return result

    def reach(self, x, y):
        assert self.output(x, y) == y

    def output(self, t, target):
        # The compiled join also leaves work inside arguments. First
        # expose the intended root, then stop at each target leaf.
        def shape(u):
            n = 0
            while isinstance(u, tuple):
                n += 1
                u = u[0]
            return u, n
        while shape(t) != shape(target):
            t = self.head(t)
        if t == target:
            return t
        if isinstance(target, tuple):
            return self.output(t[0], target[0]), self.output(t[1], target[1])
        return t

    def print_tree(self, target):
        def instructions(t):
            if isinstance(t, str):
                yield "BKEU".index(t)
            else:
                yield from instructions(t[0])
                yield from instructions(t[1])
                yield 4

        x = ((E, V), I)
        count = 0
        for branch in instructions(target):
            x = self.head(x, branch)
            if branch < 4:
                # Colour only the newly printed leaf to prevent the
                # strategy from mistaking a helper K for an output K.
                outer, ((cell, atom), tail) = x
                assert atom == "BKEU"[branch]
                x = outer, ((cell, mark(atom)), tail)
            count += 1
        final = self.head(x, 5)
        assert final[0][0] == F
        guard, output = final[0][1], final[1]
        assert self.output(output, mark(target)) == mark(target)
        return guard, count

    def pay(self, guard, i):
        # Choose increment at the first i calls. Select start at the
        # next call, even with pending reductions inside its arguments.
        for _ in range(i):
            while guard[0] != F:
                guard = self.head(guard)
            guard = guard[1]
        while guard != I:
            guard = self.head(guard, start=True)


def main():
    programs = [
        ([("signal", 0)], 2, (B, E)),
        ([("signal", 0)], 0, app(E, K, app(K, U, B))),
        ([("push", 1, 1), ("swap", 2), ("swap", 3), ("pop", 3, 3, 4),
          ("signal", 0)], 1, U),
        ([("pop", 1, 2, 0), ("signal", 1), ("swap", 2)], 0, K),
        ([("pop", 0, 1, 0), ("signal", 1)], 1, B),
    ]
    for program, i, target in programs:
        rules = Rules(program)
        guard, m = rules.print_tree(target)
        rules.pay(guard, i)
        print(f"PASS  {len(program)} states, input {i}, {m} tokens, {rules.steps} steps, target {target}")
    rules = Rules([("signal", 0)])
    rules.reach((I, "x"), "x")

    def early(t):
        if t == rules.choice:
            return rules.head(t, branch=1), True
        if isinstance(t, str):
            return t, False
        left, done = early(t[0])
        if done:
            return (left, t[1]), True
        right, done = early(t[1])
        return (t[0], right), done

    # Unfold a recursive lookup inside the library before K drops it.
    changed, found = early(rules.head((I, "x")))
    assert found
    rules.reach(changed, "x")
    print("PASS  early recursive lookup inside an erased library")
    rules.reach(app(J, "f", "b", "c"), ("f", "b"))
    rules.reach(app(P, "w", "f"), ("f", "w"))
    wrong = app(U, (K, I), I, I, "w", "f")
    rules.reach(wrong, (("f", "w"), K))
    # Mark an unopened E as counter tail and leave it untouched.
    tail = app(E, V, I)
    rules.reach(app(P, tail, "f"), ("f", tail))
    print("PASS  I, J, P, extra-K mutation and active counter tail")
    # A finite check of both stack letters. No inference about nontermination.
    for data, expected in [(N, "e"), ((Z, "r"), ("f", "r")), ((O, "r"), ("g", "r"))]:
        rules.reach(app(data, "e", "f", "g"), expected)
    print("PASS  empty, zero and one branches")


if __name__ == "__main__":
    main()
