"""Finite weak SKI path checks for C051, with the fast-halting instance T = I.

Run python3 -B experiments/check_letters.py with assertions enabled.
A replay failure is a failed test. It never proves that a path is impossible.
All nodes are interned for compactness. Editing an occurrence rebuilds its
ancestors and never changes a different occurrence of the same tree.
"""
import json
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

pairs = {}
children = {}


def app(t, *args):
    for arg in args:
        p = (t, arg)
        if p not in pairs:
            key = len(pairs)
            pairs[p] = key
            children[key] = p
        t = pairs[p]
    return t


S, K, I, Z = "SKIZ"


@lru_cache(None)
def bracket(x, t):
    if t not in children:
        return I if x == t else app(K, t)
    a, b = children[t]
    return app(S, bracket(x, a), bracket(x, b))


def lam(xs, t):
    for x in reversed(xs):
        t = bracket(x, t)
    return t


def spine(t):
    args = []
    while t in children:
        t, a = children[t]
        args.append(a)
    return t, args[::-1]


@lru_cache(None)
def feed(f, a):
    """A path f a ->* t. Contract S at the root, then each child separately."""
    h, xs = spine(f)
    if h == I and not xs:
        return a
    if h == K and len(xs) == 1:
        return xs[0]
    if h == S and len(xs) == 2:
        return app(feed(xs[0], a), feed(xs[1], a))
    return app(f, a)


def step(t):
    """Only ordinary weak steps. In particular, a bare Z is never changed."""
    h, xs = spine(t)
    if h == I and xs:
        return app(*xs)
    if h == K and len(xs) >= 2:
        return app(xs[0], *xs[2:])
    if h == S and len(xs) >= 3:
        f, g, x, *rest = xs
        return app(feed(f, x), feed(g, x), *rest)
    raise AssertionError(("stuck", h, len(xs)))


def until(t, stop):
    for _ in range(2000):
        if stop(t):
            return t
        t = step(t)
    raise AssertionError("replay fuel exhausted")


def E(f, a):
    return app(S, f, app(K, a))


def initial_level():
    result = "k"
    for t in reversed([K, S, I, Z]):
        result = app("c", t, result)
    return lam("ck", result)


def start(l):
    return app(pair, l, app(l, cons, nil))


pair = lam("lrc", app("c", "l", "r"))
nil = lam("nc", "n")
cons = lam("tunc", app("c", "t", "u"))
combine = lam("cadk", app("c", app("a", "d"), "k"))
row = lam("lcak", app("l", app(combine, "c", "a"), "k"))
grow = lam("lck", app("l", "c", app("l", app(row, "l", "c"), "k")))
advance = lam("tu", app("u", start(app(grow, "l")), lam("fv", app(pair, "l", "u"))))
P = lam("p", app("p", lam("lr", app("r", I, advance))))
G = lam("p", app("p", lam("lr", app("r", I, K))))
F = lam("yg", app("y", lam("p", app("g", app(P, "p")))))
Y0 = lam("g", app(K, K, app("g", start(initial_level()))))
delta = app(S, I, I)
omega = app(delta, delta)
B = lam("abcy", app(omega, "a", "b", "c", app("y", omega), app("y", G)))
L = app(S, app(K, app(I, B)), I)


def inputs(a, r):
    return [app(K, r) if a == K else app(K, app(K, r)), I, I]


def choose(mode, a, t, live):
    atom, xs = spine(t)
    assert atom == Z
    if mode == "literal":
        return app(a if live else L, *xs)
    M = E(E(I, a), L)
    choice = app(M, K if live else app(K, I))
    if mode == "unary":
        # The first argument must participate in the contracted prefix.
        return app(app(choice, xs[0]), *xs[1:]) if xs else None
    assert mode == "nullary"
    return app(choice, *xs)


def check(a, mode):
    H = lam("hy", app(Z, *inputs(a, app("h", "h")), app(F, "y")))
    run = app(H, H)
    y = Y0
    entries = [K, S, I, Z]
    level = entries + [app(f, x) for f, x in product(entries, repeat=2)]
    outputs = entries[1:] + level
    for target in outputs:
        yy = app(F, y)
        fork = app(Z, *inputs(a, run), yy)
        until(app(run, y), lambda t: t == fork)
        assert len(spine(fork)[1]) == 4
        until(choose(mode, a, fork, True), lambda t: t == app(run, yy))
        blocked = app(omega, *inputs(a, run), app(yy, omega), app(yy, G))
        until(choose(mode, a, fork, False), lambda t: t == blocked)
        left, display = children[blocked]
        prefix, dummy = children[left]
        fixed = until(dummy, lambda t: t == K)
        display = until(display, lambda t: children.get(t, (None,))[0] == app(K, K))
        frame, read = children[display]
        literal = until(read, lambda t: t == target)
        assert app(prefix, fixed, app(frame, literal)) == app(
            omega, *inputs(a, run), K, app(K, K, target))
        y = yy
    return len(outputs)


def controls():
    # A unary row cannot fire on the bare leaf. A nullary row can.
    for live in (True, False):
        assert choose("unary", K, Z, live) is None
        assert choose("nullary", K, Z, live) is not None
    # The literal target and an ordinary reduct must stay distinguishable.
    assert step(app(I, Z)) == Z != app(I, Z)
    # One too few K wrappers exposes an extra argument, even on fresh inputs.
    assert step(app(I, app(K, "r"), I, I)) == app(K, "r", I, I)
    assert step(app(K, "r", I, I)) == app("r", I) != "r"


if __name__ == "__main__":
    controls()
    counts = [check(a, mode) for a in (K, S, I)
              for mode in ("literal", "nullary", "unary")]
    assert counts == [23] * 9
    print(json.dumps({"status": "PASS", "systems": len(counts),
                      "targets_per_system": counts[0], "paths": sum(counts),
                      "summary": "All literal outputs and arity controls matched."}))
