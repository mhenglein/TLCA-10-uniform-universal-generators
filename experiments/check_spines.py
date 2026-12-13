"""Concrete controls for C054 and C055. Each iteration contracts one head redex.

Use immutable application pairs. No quotient by reduction or eta. No search
conclusion follows from an exhausted limit. Run with Python assertions enabled.
"""
import json

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def apply(f, *args):
    for x in args:
        f = (f, x)
    return f


def abstract(x, t):
    if isinstance(t, tuple):
        return apply("S", abstract(x, t[0]), abstract(x, t[1]))
    return "I" if t == x else ("K", t)


def bracket(names, t):
    for name in reversed(names):
        t = abstract(name, t)
    return t


def peel(t):
    args = []
    while isinstance(t, tuple):
        t, a = t
        args.append(a)
    return t, args[::-1]


def step(t):
    h, a = peel(t)
    if h == "S" and len(a) >= 3:
        return apply(a[0], a[2], (a[1], a[2]), *a[3:])
    if h == "K" and len(a) >= 2:
        return apply(a[0], *a[2:])
    if h == "I" and a:
        return apply(*a)
    return None


def at_head(t, stop):
    for _ in range(4096):
        if stop(t):
            return t
        t = step(t)
        if t is None:
            raise AssertionError("unexpected idle prefix")
    raise AssertionError("finite fixture exceeded replay limit")


def idle(t):
    return at_head(t, lambda u: step(u) is None)


def normal(t):
    h, args = peel(idle(t))
    return apply(h, *[normal(a) for a in args])


def fire(t, arg):
    """Supply one argument to an unoptimized bracket.

    Take the root redex, then the two child paths at S. A new redex
    spanning those children is deliberately left uncontracted.
    """
    h, args = peel(t)
    assert (h, len(args)) in {("I", 0), ("K", 1), ("S", 2)}
    result = step((t, arg))
    if h != "S":
        return result
    left, right = result
    return fire(*left), fire(*right)


def parts(t):
    yield t
    if isinstance(t, tuple):
        yield from parts(t[0])
        yield from parts(t[1])


def right_children(t):
    return {q[1] for q in parts(t) if isinstance(q, tuple)}


def markers():
    D = bracket("dnb", apply("b", apply("d", "d", ("K", "n")), "n"))
    J = ("K", ("K", "I"))
    L = apply(D, D, "S")
    tower = "S"
    outputs = set()
    responses = set()
    fresh = tuple(f"x{i}" for i in range(16))
    allowed = right_children((L, J)) | {"K"}
    for _ in range(13):
        t = (L, J)
        assert idle(t) == "I"
        out = normal((L, ("K", "I")))
        assert out == tower and out not in outputs
        outputs.add(out)
        assert right_children(t) <= allowed
        for u in set(parts(t)) - responses:
            assert peel(idle(apply(u, *fresh)))[0] in fresh
            responses.add(u)
        L, tower = (L, "K"), ("K", tower)
    # For the older K K (K^i S) family a fixed initial pool already fails.
    assert tower not in allowed and tower in right_children(apply("K", "K", tower))
    return len(outputs), len(responses), len(allowed)


def controls():
    H = bracket("hy", ("h", "h"))
    E = (H, H)
    for x in ("x", "S", ("K", "Z"), ("I", "I")):
        assert fire(fire(H, H), x) == E
    V = bracket("f", ("K", ("v", "f")))
    for p in (("I", "v"), apply("K", "v", "I"), apply("S", V, "I")):
        assert normal((p, "g")) == ("v", "g")
    assert normal((V, "u")) == ("K", ("v", "u"))
    # Using the bare variable as the first argument of S fails the live path.
    assert idle(apply("S", "v", "I", "g")) != ("v", "g")


if __name__ == "__main__":
    controls()
    count, targets, pool = markers()
    print(json.dumps({"status": "PASS", "markers": count, "subterms": targets,
                      "right_pool": pool, "summary": "Exit, index, right children, "
                      "responses, live paths and fixed return matched."}))
