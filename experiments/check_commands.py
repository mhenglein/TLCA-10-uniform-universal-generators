"""Finite weak SKI paths for C080. Each fire uses literal bracket steps.
A replay limit is inconclusive. Run with Python assertions enabled.
"""
import json

from check_spines import apply, bracket, fire, normal, peel, step

if not __debug__:
    raise RuntimeError("Enable Python assertions")

COPY = apply("S", "I", "I")
DROP = ("K", "I")


def program(f):
    return bracket("rsx", apply("r", "r", ("s", (f, "x"))))


def delayed(f):
    d = program(f)
    rest = ["a", "b", "c", "e"]
    t = apply(d, "r", "s", "x", *rest)
    for count in range(4096):
        h, args = peel(t)
        assert args[-len(rest):] == rest
        if h == "r":
            u, v = args[:-len(rest)]
            assert normal(v) == ("s", normal((f, "x")))
            for back in range(4096):
                if u == "r":
                    return [count, back]
                u = step(u)
                assert u is not None
            break
        t = step(t)
        assert t is not None
    raise AssertionError("fixture exceeded head limit")


def run(f, n, q):
    # P = K and G = I. The expected result is n literal K wrappers.
    # J is the identity context except for F=K, where J[z] = z I.
    d = program(f)
    loop = (d, d)
    reader = bracket("rqz", apply(("z", "I") if f == "K" else "z", "r", "q"))
    advance = bracket("rq", apply("r", "r", ("K", "q")))
    stop = bracket("rq", ("I", "q"))
    state = apply(reader, reader, q)
    for i in range(n + 1):
        op = stop if i == n else advance
        x = ("K", op) if f == COPY else op
        boundary = fire(fire(fire(d, d), state), x)
        assert boundary == (loop, (state, (f, x)))
        # Fire the three supplied arguments inside the operand of loop.
        t = fire(fire(fire(reader, reader), q), (f, x))
        if f == COPY:
            assert t == apply(f, x, reader, q)
            pair = step((f, x))
            assert pair == (("I", x), ("I", x))
            command = step((step(pair[0]), pair[1]))
        elif f == "K":
            assert t == apply(f, x, "I", reader, q)
            command = step(apply(f, x, "I"))
        else:
            assert t == apply("I", x, reader, q)
            command = step(("I", x))
        assert command == op
        state = fire(fire(command, reader), q)
        if i < n:
            q = ("K", q)
            assert state == apply(reader, reader, q)
        else:
            assert state == ("I", q) and step(state) == q
    return loop, q


if __name__ == "__main__":
    paths = [delayed(f) for f in ("I", "K", COPY, DROP)]
    visits = 0
    for seed in ("Z", ("Z", "I"), ("I", "K")):
        for f in ("I", "K", COPY):
            expected = seed
            for length in range(8):
                assert run(f, length, seed) == ((program(f), program(f)), expected)
                expected = ("K", expected)
                visits += 1
        assert step((DROP, seed)) == "I"
    print(json.dumps({"status": "PASS", "delayed": paths, "visits": visits,
                      "summary": "Trailing suffix, delayed slots, reader paths "
                      "and literal payloads matched."}))
