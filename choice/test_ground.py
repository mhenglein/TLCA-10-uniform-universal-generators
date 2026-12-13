"""Regression checks independent of the proof of completeness."""
import itertools
import unittest
from functools import cache

from ground import Algebra, classify


PARITY = [[[0, 0], [1, 1]], [[0, 1], [1, 0]]]
ALL_PAIRS = [[[0, 0], [0, 1], [1, 0], [1, 1]], [[1, 1]]]
THREE = [[[0, 0], [1, 1], 2], [[0, 1], [1, 0]], [[0, 0], [0, 1]]]


def tree(t):
    return t if type(t) is int else (tree(t[0]), tree(t[1]))


def leaves(t):
    return 1 if type(t) is int else leaves(t[0]) + leaves(t[1])


def steps(rules, t):
    if type(t) is int:
        for u in rules[t]:
            yield tree(u)
    else:
        l, r = t
        for a in steps(rules, l):
            yield (a, r)
        for b in steps(rules, r):
            yield (l, b)


def direct(rules, src, limit):
    # Leaf counts never decrease. The bound is only for these independent tests.
    todo = [src] if leaves(src) <= limit else []
    reached = set(todo)
    while todo:
        for u in steps(rules, todo.pop()):
            if leaves(u) <= limit and u not in reached:
                todo.append(u)
                reached.add(u)
    return reached


def trees(n, k):
    if k == 1:
        yield from range(n)
    for i in range(1, k):
        yield from itertools.product(trees(n, i), trees(n, k - i))


def plug(p, t):
    if p is None:
        return t
    if type(p) is int:
        return p
    return (plug(p[0], t), plug(p[1], t))


class GroundTest(unittest.TestCase):
    def test_separations(self):
        self.assertEqual(classify(PARITY), {"bare": None, "single": None,
                         "uniform": {"source": 0, "pattern": (None, None)}})
        for table in (ALL_PAIRS, THREE):
            out = classify(table)
            self.assertIsNone(out["bare"])
            self.assertIsNotNone(out["single"])
            self.assertEqual(out["uniform"], out["single"])

    def test_boundaries(self):
        for key in ("single", "uniform"):
            self.assertIsNotNone(classify([])[key])
            for rows in ([[]], [[1], [0]], [[[0, [0, 0]]]], [[0, 0]]):
                self.assertIsNone(classify(rows)[key])
        self.assertIsNone(classify([])["bare"])
        self.assertEqual(classify([[[0, 0], [0, 0]]])["bare"], 0)
        for rows in ([[True]], [[1]], [[[0]]], [[-1]], [None]):
            with self.assertRaises(ValueError):
                classify(rows)

    def test_deterministic(self):
        # C010, all two-symbol right sides with at most two leaves.
        values = [0, 1, [0, 0], [0, 1], [1, 0], [1, 1]]
        for x, y in itertools.product(values, repeat=2):
            expected = (x, y) in [(1, [0, 0]), ([1, 1], 0)]
            for item in classify([[x], [y]]).values():
                self.assertEqual(item is not None, expected, (x, y))

    def test_exact_profiles(self):
        total = 0
        for rows in (PARITY, ALL_PAIRS, THREE, [[1], [0, [0, [1, 1]]]], [[1], [[0, 0]]]):
            alg = Algebra(rows)
            reachable = {s: direct(rows, s, 4) for s in alg.pool}

            @cache
            def profile(t):
                if type(t) is int:
                    return alg.inverse([t])
                return alg.join(profile(t[0]), profile(t[1]))

            for k in range(1, 5):
                for t in trees(len(rows), k):
                    self.assertEqual(profile(t), {s for s in alg.pool if t in reachable[s]})
                    self.assertIn(profile(t), alg.profiles)
                    total += 1
        self.assertEqual(total, 879)

    def test_returned_patterns(self):
        for rows in (PARITY, ALL_PAIRS, THREE, [[1], [[0, 0]]]):
            for mode in ("single", "uniform"):
                cert = classify(rows)[mode]
                if cert is None:
                    continue
                src, ctx = tree(cert["source"]), cert["pattern"]
                targets = [plug(ctx, t) for k in (1, 2) for t in trees(len(rows), k)]
                self.assertTrue(set(targets) <= direct(rows, src, max(map(leaves, targets))))


if __name__ == "__main__":
    unittest.main(verbosity=2)
