"""Independent weak reduction checks on compact fixtures, no search for impossibility."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
import gates104 as g
from check_spines import apply, fire, peel, step, bracket


def compact(t):
    return g.app(compact(t[0]), compact(t[1])) if isinstance(t, tuple) else t


class Gates104(unittest.TestCase):
    def test_whole_redex(self):
        for n in range(1, 6):
            for t in g.trees(n):
                h, xs = peel(t)
                expected = step(t) if len(xs) == {"S": 3, "K": 2, "I": 1}.get(h) else None
                self.assertEqual(g.root(compact(t)), compact(expected))

    def test_substitution(self):
        for n in range(1, 5):
            for t in g.trees(n):
                fun = bracket("y", t)
                actual = apply("h", "x", "b")
                expected = g.expand(t, actual)
                self.assertEqual(fire(fun, actual), expected)
                self.assertEqual(g.supply(compact(fun), compact(actual)), compact(expected))

    def test_premature_choice(self):
        self.assertIsNone(g.gate("Z", 1, "I", "K"))
        self.assertEqual(g.gate("Z", 0, "I", "K"), g.app("I", "K"))
        self.assertNotEqual(g.display(1, "I"), g.display(2, "I"))
        self.assertNotEqual(g.display(1, "I"), g.app("K", "I", "I"))
