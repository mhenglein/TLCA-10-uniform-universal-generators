"""Replay the cycle 1 -> 2 -> 1 in C063. Each block uses the old pair twice."""
import json
from itertools import product

from check_letters import S, K, I, Z, app, children, lam, spine, step, until, E, feed
from check_register import G, P, q0, h, B

f = lam("st", "t")
g = lam("st", app("s", "s"))
d = lam("rfgstxy", app("r", "r", "f", "g", app("x", app("f", "s", "t")),
                       app("y", app("g", "s", "t"))))
D = app(d, d, f, g)
A = app(D, I, I)
M = E(E(I, A), B)
erase = app(K, I)
U = (app(K, app(K, q0)), erase)
W = (erase, P, K, erase)
V = (erase, G)
T = lam("ry", app(K, app("r", "r", app("y", *W)), app("y", *V)))
loop = app(T, T)


def apply_binders(body, *args):
    for a in args:
        body = feed(body, a)
    return body


def choose(mode, term, branch):
    head, xs = spine(term)
    assert head == Z and branch in (A, B)
    if mode == "unary" and not xs:
        return None
    if mode != "literal":
        assert mode in ("nullary", "unary")
        b = K if branch == A else erase
        call = app(M, b, *xs)
        assert until(call, lambda t: t == app(branch, *xs)) == app(branch, *xs)
    return xs


def block(s, t, x, y):
    """Take the bracket path, then reduce each result independently."""
    fst, snd = app(f, s, t), app(g, s, t)
    red = apply_binders(d, d, f, g, s, t, x, y)
    assert red == app(D, app(x, fst), app(y, snd))
    assert apply_binders(f, s, t) == t
    assert apply_binders(g, s, t) == app(s, s)
    # Do not contract the newly constructed P q or G q.
    left = app(x, t)
    right = app(y, app(s, s))
    if x != K:
        left = step(left)
    if y == erase:
        right = step(right)
    else:
        assert y in (P, G) and spine(s)[0] == K
        right = app(y, step(app(s, s)))
    return left, right


def visit(mode):
    y = app(Z, *U)
    atoms = [K, S, I, Z]
    targets = atoms + atoms + [app(a, b) for a, b in product(atoms, repeat=2)]
    assert len(set(targets)) == 20
    for n, want in enumerate(targets):
        fork = apply_binders(T, T, y)
        left, show = children[fork]
        root, recur = children[left]
        run, nxt = children[recur]
        assert root == K and run == loop and nxt == app(y, *W)
        assert show == app(y, *V) and step(fork) == recur
        for x in choose(mode, nxt, B):
            assert apply_binders(h, h, x) == B
        xs = choose(mode, show, A)
        assert tuple(xs) == U + W * n + V
        state = block(I, I, *xs[:2])
        q = q0
        assert state == (app(K, q), I)
        for j in range(2, len(xs) - 2, 4):
            mid = block(*state, *xs[j:j+2])
            q = app(P, q)
            assert mid == (I, q)
            state = block(*mid, *xs[j+2:j+4])
            assert state == (app(K, q), I)
        a, b = block(*state, *xs[-2:])
        assert (a, b) == (I, app(G, q))
        target = until(b, lambda t: t == want)
        assert app(root, app(run, B), app(D, a, target)) == app(K, app(loop, B), app(D, I, want))
        y = nxt
    return len(targets)


if __name__ == "__main__":
    assert choose("unary", Z, A) is None and choose("nullary", Z, A) == []
    # Stopping halfway through a block leaves a partial S.
    head, args = spine(apply_binders(d, d, f, g, I, I, "x"))
    assert head == S and len(args) == 2
    assert apply_binders(g, "v", I) == app("v", "v") != "v"
    assert apply_binders(f, I, "v") == "v"
    visits = [visit(mode) for mode in ("literal", "nullary", "unary")]
    assert visits == [24] * 3
    print(json.dumps({"status": "PASS", "paths": sum(visits), "systems": 3,
                      "distinct_targets": 20, "cycle_length": 2,
                      "summary": "Both transfers, one erasure, partial block and literal endpoints matched."}))
