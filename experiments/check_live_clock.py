"""Check the literal SKI bracket and periodic controls in C074."""
import json
from check_spines import apply, bracket, fire, normal, peel, step

body = apply("r", "r", "f", "g", ("f", "s"), ("x", apply("g", "s", "q")))
code = bracket("rfgsq", ("S", bracket("x", body)))
toggle = bracket("z", apply("z", ("K", "I"), "K"))
good = bracket("z", apply("z", "I", bracket("v", ("v", "I"))))
bad = bracket("z", apply("z", "I", ("K", "I")))


def head(term, guard):
    for count in range(32768):
        guard(term)
        successor = step(term)
        if successor is None:
            return count, term
        term = successor
    raise AssertionError("head path exceeded the fixture limit")


def templates():
    def run(term):
        return head(term, lambda _: None)

    n, partial = run(apply(code, "r", "f", "g", "s", "q"))
    assert partial[0] == "S"
    m, result = run((partial[1], "x"))
    r, slots = peel(result)
    assert r == "r" and len(slots) == 5
    first = [run(arg) for arg in slots[:3]]
    assert [v for _, v in first] == ["r", "f", "g"]
    assert normal(slots[3]) == ("f", "s")
    assert normal(slots[4]) == ("x", apply("g", "s", "q"))
    return [n, m, *(k for k, _ in first)]


def align(a, g, word):
    # Match the original literal prefix and untouched suffix at every step.
    tails = [[apply(a, *word[:j]), *word[j:]] for j in range(len(word) + 1)]
    seen = set()

    def guard(term):
        h, args = peel(term)
        matches = [j for j, tail in enumerate(tails) if args[-len(tail):] == tail]
        assert len(matches) == 1
        j = matches[0]
        count = len(args) - len(tails[j])
        assert count >= 1 and (count > 1 or h != "K")
        seen.add(j)

    steps, idle = head(apply(code, code, toggle, g, "K", "I", a, *word), guard)
    assert seen == set(range(len(tails)))
    h, args = peel(idle)
    assert h == "S" and len(args) == 2 and args[-1] == apply(a, *word)
    return steps + 1


def children(t):
    h, args = peel(t)
    assert h == "S" and len(args) == 2
    return args


def update(g, clock, data, live, x):
    partial = code
    for y in [code, toggle, g, clock, data]:
        partial = fire(partial, y)
    p, old = children((partial, live))
    assert old == live
    # Follow the address through partial heads, without reducing the clock.
    address = children(children(children(p)[0])[1])[1]
    assert address == ("K", clock)
    fork = step(apply(partial, live, x))
    assert fork == ((p, x), (live, x))
    output = (fire(*fork[0]), fork[1])
    new_clock = (toggle, clock)
    new_data = (x, apply(g, clock, data))
    assert output == apply(code, code, toggle, g, new_clock, new_data, (live, x))
    return new_clock, normal(new_data), (live, x)


def phases(g, target):
    # A constant instruction writes K target at time one. Alternate I and K.
    clock, data, live = "K", "I", "K"
    instructions = [("K", ("K", target)), "I", "K", "I", "K", "I"]
    for n, x in enumerate(instructions):
        assert normal(clock) == ("K" if n % 2 == 0 else ("K", "I"))
        clock, data, live = update(g, clock, data, live, x)
        expected = target if g == good or n == 0 else "I"
        assert data == (("K", expected) if n % 2 == 0 else expected)
    return len(instructions)


if __name__ == "__main__":
    counts = templates()
    word = ["a", ("I", "b"), "Z"]
    visits = [align(a, g, word[:n]) for a in "SKI" for g in (good, bad)
              for n in range(len(word) + 1)]
    updates = sum(phases(g, t) for g in (good, bad) for t in ("Z", ("K", "Z")))
    print(json.dumps({"status": "PASS", "head_lengths": counts, "paths": len(visits),
                      "states": sum(visits), "updates": updates,
                      "summary": "Live prefixes, clock address and alternating reads matched."}))
