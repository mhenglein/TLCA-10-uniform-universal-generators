"""Finite paths for repeated calls on one input. No negative search."""
import json
from itertools import product

from check_spines import apply, bracket, fire, idle, normal, parts, peel, step

if not __debug__:
    raise RuntimeError("Enable Python assertions")

PAIR = bracket("abz", apply("z", "a", "b"))
PROJECT = [bracket("ab", x) for x in "ab"]
KILL = ("K", (apply("S", "I", "I"), apply("S", "I", "I")))
DATA = ["v", "Z", ("I", "Z"), apply("K", "S", "K")]


def replay(path, payload):
    # The same y must take all decisions. The controller sees only its tuple.
    body = "v"
    for bit in reversed(path):
        children = ["K", "K"]
        children[bit] = body
        body = apply("y", *children)
    a = bracket("vy", body)
    actual = fire(fire(a, payload), PAIR)
    for bit in path:
        h, args = peel(actual)
        assert apply(h, *args[:-2]) == PAIR
        left, right = args[-2:]
        offered = fire(fire(fire(PAIR, left), right), PROJECT[bit])
        assert offered == apply(PROJECT[bit], left, right)
        actual = fire(fire(PROJECT[bit], left), right)
    assert actual == payload
    # The other branch erases the first argument before any further application.
    assert step((KILL, payload)) == KILL[1]


def example():
    left = ("y", apply("S", "K", "v"))
    negative = bracket("vy", apply("y", left, "y"))
    positive = bracket("vy", apply("y", left, ("y", "v")))
    prefix = normal((negative, "v"))
    assert "v" in set(parts(prefix))
    assert normal((prefix, "y")) == apply("y", left, "y")
    assert normal((left[1], "z")) == "z"
    for value in DATA:
        # First choose the second operand. The next call needs padding.
        term = apply(positive, value, PAIR, PROJECT[1], "I", PROJECT[0])
        # Stop at the literal payload, even when it is itself a redex.
        for _ in range(4096):
            if term == value:
                break
            term = step(term)
            assert term is not None
        assert term == value


def visits(t, delivered, addr=()):
    h, args = peel(idle(t))
    assert h in delivered
    skip = delivered[h]
    out = [(addr, h, skip, skip + len(args))]
    for i, sub in enumerate(args, start=skip + 1):
        out += visits(sub, delivered, addr + (i,))
    return out


def merge():
    # S I I duplicates a single occurrence, the argument of the inner K is lost.
    def tree(x):
        return apply("S", "I", "I", apply("K", x, "dead"))

    old = visits(tree(("a", "b")), {"a": 0, "b": 0, "dead": 0})
    new = visits(tree("d"), {"d": 1, "dead": 0})
    assert old == [((), "a", 0, 2), ((1,), "b", 0, 0),
                   ((2,), "a", 0, 1), ((2, 1), "b", 0, 0)]
    assert new == [((), "d", 1, 2), ((2,), "d", 1, 1)]
    assert [(p, n) for p, _, _, n in new] == [
        (p, n) for p, a, _, n in old if a == "a"]


def check():
    merge()
    example()
    paths = 0
    for n in range(1, 6):
        for bits in product((0, 1), repeat=n):
            for value in DATA:
                replay(bits, value)
            paths += 1
    return {"status": "PASS", "binary_paths": paths, "literal_outputs": paths * len(DATA),
            "padded_outputs": len(DATA), "visits_before": 4, "visits_after": 2,
            "summary": "Repeated selectors, retained variable and duplicate visits matched."}


if __name__ == "__main__":
    print(json.dumps(check()))
