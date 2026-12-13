"""Literal path fixtures for C056 and C057. Run with Python assertions enabled."""
import json
from itertools import product
from check_letters import (S, K, I, Z, app, lam, children, E, feed, grow,
                           initial_level, spine, step, until)

cell = lam("tuf", app("f", "t", "u"))
stream = lam("dl", app("l", cell, app("d", "d", app(grow, "l"))))
q0 = app(stream, stream, initial_level())
P = lam("q", app("q", app(K, I)))
G = lam("q", app("q", K))
U = app(K, q0)

d = lam("rsx", app("r", "r", app("x", "s")))
D = app(d, d)
h = lam("rx", app("r", "r"))
B = app(h, h)
A = app(D, I)
M = E(E(I, A), B)
T = lam("ry", app(K, app("r", "r", app("y", P)), app("y", G)))
loop = app(T, T)


def choose(mode, call, branch):
    z, inputs = spine(call)
    assert z == Z and branch in (A, B)
    if mode == "literal":
        return app(branch, *inputs)
    b = K if branch == A else app(K, I)
    if mode == "unary":
        if not inputs:
            return None
        chosen = app(app(M, b, inputs[0]), *inputs[1:])
    else:
        assert mode == "nullary"
        chosen = app(app(M, b), *inputs)
    return until(chosen, lambda t: t == app(branch, *inputs))


def consume(call, branch):
    """Reduce to the reset or state term without reducing its argument."""
    _, xs = spine(call)
    inputs = xs[len(spine(branch)[1]):]
    assert call == app(branch, *inputs)
    state = I
    for x in inputs:
        if branch == B:
            assert feed(feed(h, h), x) == B
        else:
            red = feed(feed(feed(d, d), state), x)
            state = app(x, state)
            assert red == app(D, state)
    return B if branch == B else app(D, state)


def outputs(mode):
    y = app(Z, U)
    first = [K, S, I, Z]
    targets = first + first + [app(a, b) for a, b in product(first, repeat=2)]
    assert len(set(targets)) == 20
    for want in targets:
        fork = feed(feed(T, T), y)
        left, display = children[fork]
        root, recur = children[left]
        assert root == K
        run, nxt = children[recur]
        assert run == loop and nxt == app(y, P) and display == app(y, G)
        assert step(fork) == app(loop, nxt)
        reset = consume(choose(mode, nxt, B), B)
        show = consume(choose(mode, display, A), A)
        wrapper, read = children[show]
        literal = until(read, lambda t: t == want)
        assert app(root, app(run, reset), app(wrapper, literal)) == app(
            K, app(loop, B), app(D, want))
        y = nxt
    return len(targets)


def slots(size):
    """At each possible interior position, leave just that K uncontracted."""
    H = lam("hsx", app("h", "h", app(K, "s", "x")))
    xs = [f"v{i}" for i in range(size)]
    states = [I]
    for x in xs:
        r = feed(feed(feed(H, H), states[-1]), x)
        states.append(app(K, states[-1], x))
        assert r == app(H, H, states[-1])
    for j, x in enumerate(xs):
        s = states[-1]
        for _ in xs[j+1:]:
            s = step(s)
        kprev, actual = children[s]
        k, prev = children[kprev]
        for _ in xs[:j]:
            prev = step(prev)
        keep = app(k, prev, actual)
        assert keep == app(K, I, x) and step(keep) == I
    return size


if __name__ == "__main__":
    for branch in (A, B):
        assert choose("unary", Z, branch) is None
        assert choose("nullary", Z, branch) == branch
    for term in (feed(feed(d, d), I), feed(h, h)):
        head, args = spine(term)
        assert head == S and len(args) == 2
    assert step(app(I, Z)) == Z != app(I, Z)
    missing = consume(app(D, I, P, G), A)
    assert missing == app(D, app(G, app(P, I)))
    assert missing != app(D, app(G, app(P, q0)))
    visits = [outputs(mode) for mode in ("literal", "nullary", "unary")]
    assert visits == [24] * 3
    print(json.dumps({"status": "PASS", "paths": sum(visits), "systems": 3,
                      "distinct_targets": 20, "slots": sum(map(slots, range(33))),
                      "summary": "Literal paths, missing initializer, arities and slots matched."}))
