"""Literal finite controls for §31. No bounded search is used as a proof."""
import json

from check_spines import apply, bracket, fire, peel, step

if not __debug__:
    raise RuntimeError("Enable Python assertions")

DELTA = apply("S", "I", "I")
OMEGA = (DELTA, DELTA)
DROP = ("K", "I")
D = bracket("rfabx", apply("r", "r", "f", ("a", "x"), ("b", "f")))


def supply(term, *args):
    for arg in args:
        term = fire(term, arg)
    return term


def slots(f, y, word):
    """Use the literal S at entry. Leave both computed calls untouched."""
    df = apply(D, D, f)
    pair = apply("S", df, "I")
    first = step((pair, y))
    assert first == apply(df, y, ("I", y))
    state = first[0], step(first[1])
    a = b = y
    for x in word:
        assert state == apply(df, a, b)
        state = supply(D, D, f, a, b, x)
        a, b = (a, x), (b, f)
    assert state == apply(df, apply(y, *word), apply(y, *([f] * len(word))))
    # Supply the four state arguments but no next command.
    display = supply(D, D, f, a, b)
    root, args = peel(display)
    assert root == "S" and len(args) == 2 and step(display) is None
    assert args[1] == apply("S", ("K", b), ("K", f))
    return state[0][1], state[1]


def updates(f, count, payload):
    # H(v,z) = z (K I) v with c = K I, or z v with c = I.
    identity = f == "I"
    mid = [DROP] if identity else []
    command = DROP if identity else "I"
    final = "I" if identity else OMEGA
    block = bracket("rqzu", apply("r", "r", apply("z", *mid, ("u", "q"))))
    a = (block, block)
    start = (a, "S")
    live = dummy = "S"
    word = []
    for u in ["K"] * count + [("K", payload)]:
        word.extend([command, u])
        left = supply(block, block, live, command, u)
        right = supply(block, block, dummy, f, f)
        assert left[0] == right[0] == a
        active, other = left[1], right[1]
        if identity:
            active, other = step(active), step(other)
        assert step(active) == (u, live)
        assert step(other) == final
        live, dummy = step(active), step(other)
    x, z = slots(f, start, word)
    assert x == apply(start, *word) and z == apply(start, *([f] * len(word)))
    assert live[1] == apply_power("K", count, "S")
    assert step(live) == payload and dummy == final


def apply_power(f, count, value):
    for _ in range(count):
        value = f, value
    return value


def check():
    displays = runs = 0
    for n in range(8):
        inputs = [f"x{i+2}" for i in range(n)]
        for f in ["I", OMEGA, ("K", OMEGA)]:
            l, r = slots(f, "x1", inputs)
            assert peel(l) == ("x1", inputs)
            assert peel(r) == ("x1", [f] * n)
            displays += 1
    for f in ["I", ("K", OMEGA)]:
        for n in range(5):
            for target in ["Z", ("I", "Z"), apply("K", "S", "K")]:
                updates(f, n, target)
                runs += 1
    return {"status": "PASS", "displays": displays, "outputs": runs,
            "summary": "Both slots, protected address and literal block outputs matched."}


if __name__ == "__main__":
    print(json.dumps(check()))
