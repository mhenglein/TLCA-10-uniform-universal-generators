"""Head alignments and marker controls for C069. Run with assertions enabled."""
import json
from check_spines import apply, bracket, fire, normal, peel, step

d = bracket("rft", ("S", bracket("x", apply("r", "r", "f", ("x", ("f", "t"))))))


def path(term):
    for count in range(4096):
        nxt = step(term)
        if nxt is None:
            return count, term
        term = nxt
    raise AssertionError("fixed template exceeded replay limit")


def templates():
    n, partial = path(apply(d, "r", "f", "t"))
    assert partial[0] == "S"
    m, active = path((partial[1], "x"))
    head, (u, v, t) = peel(active)
    assert head == "r"
    i, r = path(u)
    j, f = path(v)
    assert (r, f, normal(t)) == ("r", "f", ("x", ("f", "t")))
    return [n, m, i, j]


def align(a, f, inputs):
    """Recover the prefix by inspecting each actual state, without templates."""
    state = apply(d, d, f, "I", a, *inputs)
    seen = set()
    for count in range(8192):
        head, args = peel(state)
        matches = []
        for j in range(len(inputs) + 1):
            tail = [apply(a, *inputs[:j]), *inputs[j:]]
            if args[-len(tail):] == tail:
                matches.append((j, len(args) - len(tail)))
        assert len(matches) == 1
        j, length = matches[0]
        assert length >= 1 and (length > 1 or head != "K")
        seen.add(j)
        nxt = step(state)
        if nxt is None:
            assert head == "S" and len(args) == 2
            assert args[-1] == apply(a, *inputs)
            assert seen == set(range(len(inputs) + 1))
            return count + 1
        state = nxt
    raise AssertionError("alignment fixture exceeded replay limit")


def marker(n):
    # F ignores its input. The live slot can still hold a complete marker.
    f = ("K", "I")
    payload = "I"
    for _ in range(n):
        payload = ("K", payload)
    s, t = "K", "I"
    for x in ("K", payload):
        partial = fire(fire(fire(d, d), f), t)
        first = step(apply(partial, s, x))
        assert first == ((partial[1], x), (s, x))
        t, s = (x, (f, t)), (s, x)
        assert fire(*first[0]) == apply(d, d, f, t)
    assert s == apply("K", "K", payload) and step(s) == "K"
    assert step((f, payload)) == "I"


if __name__ == "__main__":
    lengths = templates()
    word = ("a", ("I", "b"), "c", "d", "Z")
    runs = [align(a, f, word[:k]) for a in "SKI"
            for f in [("K", "I"), apply("S", "I", "I")]
            for k in range(len(word) + 1)]
    for n in range(13):
        marker(n)
    print(json.dumps({"status": "PASS", "head_lengths": lengths,
                      "paths": len(runs), "states": sum(runs), "markers": 13,
                      "summary": "Live prefixes, untouched suffixes and hidden markers matched."}))
