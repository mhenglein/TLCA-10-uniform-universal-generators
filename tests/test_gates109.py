"""Independent stack replay and finite checks of the Omega suffix argument."""
from functools import lru_cache
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
import gates109 as g
from check_spines import apply, peel, step


def replay(t, steps, first, second):
    """Run an argument stack directly, without the script's spine or root."""
    args = []
    for i in range(steps):
        while t in g.children:
            t, a = g.children[t]
            args.append(a)
        if i in (first, second):
            assert t == g.S and len(args) == (6 if i == first else 5)
        a = args.pop()
        if t == g.I:
            t = a
        elif t == g.K:
            args.pop()
            t = a
        else:
            assert t == g.S
            b, c = args.pop(), args.pop()
            args.extend([g.app(b, c), c])
            t = a
    return g.app(t, *reversed(args))


def one_step(t):
    """All whole-tree one-step reducts of a small ordinary tuple tree."""
    if isinstance(t, tuple):
        h, args = peel(t)
        if len(args) == {"I": 1, "K": 2, "S": 3}.get(h):
            yield step(t)
        f, a = t
        for p in one_step(f):
            yield p, a
        for q in one_step(a):
            yield f, q


class Gates109(unittest.TestCase):
    def test_concrete_unreduced_children(self):
        @lru_cache(None)
        def instance(t):
            if t in g.children:
                f, a = g.children[t]
                return g.app(instance(f), instance(a))
            return values.get(t, t)

        values = dict(f0=g.D[0], f1=g.D[1], w0=g.initial, q0=g.zero)
        todo = [g.first_record()]
        self.assertEqual(instance(todo[0]), g.app(g.M, g.K))
        suffix = [g.omega, g.Z]
        for i in range(3):
            x, c = f"x{i}", f"c{i}"
            values[x] = g.app(g.I, g.Z)
            values[c] = g.app(g.K, g.I) if i % 2 else g.app(g.Z, g.S)
            nxt = []
            for u in todo:
                children, first, second, steps = g.answer(u, x, c, suffix)
                actual = instance(g.app(u, x, c, *suffix))
                expected = instance(g.app(c, *children, *suffix))
                self.assertEqual(replay(actual, steps, first, second), expected)
                nxt.extend(children)
            todo = nxt

    def test_reject_early_loss(self):
        with self.assertRaises(AssertionError):
            g.answer(g.lam("xc", g.K), "x", "c", [])

    def test_omega(self):
        # Compare all contractions with the two indices up to depth ten.
        nests = [apply("S", "I", "I")]
        for _ in range(10):
            nests.append(("I", nests[-1]))
        frontier = {(0, 0)}
        seen = set()
        for _ in range(10):
            nxt = set()
            for i, j in frontier:
                tree = nests[i], nests[j]
                seen.add(tree)
                moves = {(i-1, j)} if i else {(j+1, j+1)}
                if j:
                    moves.add((i, j-1))
                expected = {(nests[a], nests[b]) for a, b in moves}
                self.assertEqual(set(one_step(tree)), expected)
                nxt.update(moves)
            frontier = nxt
        for base in seen:
            for code in ("S", ("K", "S")):
                for tail in ((), ("p",), ("q", "p")):
                    actual = set(one_step(apply(base, code, *tail)))
                    expected = {apply(t, code, *tail) for t in one_step(base)}
                    self.assertEqual(actual, expected)
