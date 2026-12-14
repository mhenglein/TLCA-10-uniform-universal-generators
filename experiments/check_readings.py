"""Literal finite witnesses for §29. A failed replay is inconclusive."""
import json

from check_commands import DROP, program
from check_spines import apply, bracket, fire, peel, step


def display(f, inputs):
    """Return the arm of the partial S and check the preceding capped call."""
    d = program(f)
    s = inputs[0]
    for x in inputs[1:]:
        call = fire(fire(fire(d, d), s), x)
        s = (s, (f, x))
        assert call == ((d, d), s)
    head, args = peel(apply(d, d, s))
    assert head == "S" and len(args) == 4 and args[-1] == s
    tree = fire(fire(d, d), s)
    for h, k, i in (("S", 2, 1), ("S", 2, 0), ("K", 1, 0)):
        a, args = peel(tree)
        assert a == h and len(args) == k and step(tree) is None
        tree = args[i]
    assert tree == apply(inputs[0], *((f, x) for x in inputs[1:]))
    return tree


def supply(t, args):
    for a in args:
        t = fire(t, a)
    return t


def encoded(names, b):
    return bracket(names + ["z"], apply("z", *names, b))


def select(names, t, i):
    """One actual calling sequence. Never contract the selected payload."""
    h, args = peel(t)
    # The encoded function itself is a partial S, even at width zero.
    assert h == "S" and len(args) >= 2
    selected = names + ["payload"]
    selector = bracket(selected, selected[i])
    actual = args[2:]
    assert len(actual) <= len(names)
    padded = actual + ["I"] * (len(names) - len(actual))
    body = supply(apply(h, *args[:2]), padded + [selector])
    head, spine = peel(body)
    k = len(selected)
    assert apply(head, *spine[:-k]) == selector
    assert spine[-k:-1] == padded
    return supply(selector, spine[-k:])


def read(names, tree, i):
    if i:
        request = select(names, tree, i - 1)
        assert request[0] == "I"
        tree = step(request)
    return select(names, tree, len(names))


def check():
    reads = paid = displays = 0
    for n in range(1, 6):
        values = [("I", apply("K", *["I"] * i)) for i in range(n)]
        for width in (n - 1, n):
            names = ["a" + str(i) for i in range(width)]
            inputs = [encoded(names, b) for b in values]
            tree = display("I", inputs)
            displays += 1
            for i, b in enumerate(values):
                assert read(names, tree, i) == b
                reads += 1
        # The paid selection is an inspection only. The ordinary step erases.
        inputs = ["x" + str(i) for i in range(n)]
        h, args = peel(display(DROP, inputs))
        assert h == inputs[0]
        assert len(args) == n - 1
        for x, t in zip(inputs[1:], args):
            assert peel(t) == ("K", ["I", x]) and step(t) == "I"
            paid += 1
    return {"status": "PASS", "displays": displays, "reads": reads,
            "paid": paid, "summary": "Cap four, fixed address, shared encoding "
            "and erasing control matched."}


if __name__ == "__main__":
    print(json.dumps(check()))
