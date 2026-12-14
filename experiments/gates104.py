"""Literal witnesses and residual checks for the two restricted gates.

Use the compact tree constructors from check_letters for inputs and stream.
The evaluator checks the ordinary redex itself, one node at a time.
Every requested output is a literal tree, including unreduced occurrences of Z.
"""
from functools import lru_cache
from itertools import product
import json

from check_letters import E, I, K, S, Z, app, children, lam, omega, spine
from check_register import G, P, q0
from check_spines import apply, parts, peel, step


def root(t):
    """One SKI step exactly at the root, or None."""
    if t not in children:
        return None
    f, x = children[t]
    if f == I:
        return x
    if f not in children:
        return None
    g, y = children[f]
    if g == K:
        return y
    if g not in children:
        return None
    s, z = children[g]
    if s == S:
        return app(z, x, app(y, x))
    return None


@lru_cache(None)
def supply(f, x):
    """Contract a saturated root and, just for S, replay its two child paths."""
    out = root(app(f, x))
    if out is None:
        return app(f, x)
    if f in children and children[f][0] != K:
        left, right = children[out]
        return app(supply(*children[left]), supply(*children[right]))
    return out


def path(t, want):
    for _ in range(4096):
        if t == want:
            return t
        a, xs = spine(t)
        count = {I: 1, K: 2, S: 3}.get(a)
        assert count and len(xs) >= count, "unexpected idle prefix"
        f = app(a, *xs[:count-1])
        t = app(supply(f, xs[count-1]), *xs[count:])
    raise AssertionError("inconclusive path beyond replay limit")


def gate(t, mode, program, selector):
    """Fire Z at the tip only, forcing a first argument in the unary case."""
    head, inputs = spine(t)
    assert head == Z and mode in (0, 1) and selector in (K, app(K, I))
    if mode:
        if not inputs:
            return None
        return app(app(program, selector, inputs[0]), *inputs[1:])
    return app(program, selector, *inputs)


def display(q, t):
    out = Z
    for _ in range(q):
        out = app(K, t, out)
    return out


def visits(mode, q):
    m = E(E(I, I), app(K, omega))
    assert gate(Z, 1, m, K) is None
    test, push = app(K, I), K
    tail = app("r", "r", app(push, "u"), app(P, "p"))
    show = app(K, app(K, app(Z, tail)), display(q, app(G, "p")), I)
    h = lam("rup", app(test, "u", app(K, app(K, show)), I, I))
    alphabet = [K, S, I, Z]
    targets = alphabet + alphabet + [app(x, y) for x, y in product(alphabet, repeat=2)]
    assert len(set(targets)) == 20
    n, p = I, q0
    source = app(h, h, n, p)
    for t in targets:
        assert source == app(h, h, n, p)
        stage = supply(supply(supply(h, h), n), p)
        nxt = app(h, h, app(push, n), app(P, p))
        live = app(Z, nxt)
        read = app(G, p)
        out = app(K, app(K, live), display(q, read), I)
        path(stage, out)

        # Stop inside the fixed K. Read each occurrence without changing Z.
        head, args = spine(out)
        assert head == K and args[2:] == [I]
        dead = path(gate(children[args[0]][1], mode, m, app(K, I)), omega)
        branch = args[1]
        for _ in range(q):
            label, pair = spine(branch)
            assert label == K and len(pair) == 2
            path(pair[0], t)
            branch = pair[1]
        assert branch == Z
        target = app(K, app(K, dead), display(q, t), I)
        head, (fixed, data, right) = spine(target)
        assert head == K and fixed == app(K, omega) and right == I
        assert root(data) == t

        # Continue from the same fork using a separate choice.
        path(out, live)
        source = path(gate(live, mode, m, K), nxt)
        n, p = app(push, n), app(P, p)
    return len(targets)


@lru_cache(None)
def trees(n):
    if n == 1:
        return tuple("SKIy")
    return tuple((l, r) for i in range(1, n)
                 for l in trees(i) for r in trees(n-i))


def expand(t, label):
    if isinstance(t, tuple):
        return expand(t[0], label), expand(t[1], label)
    return label if t == "y" else t


def head(t):
    for _ in range(4096):
        r = step(t)
        if r is None:
            return peel(t)
        t = r
    raise AssertionError("inconclusive head limit")


def packed():
    """Compress at y, reinsert its served prefix, compare literal raw operands."""
    seen = matches = copied = duplicated = 0
    for n in range(1, 6):
        for t in trees(n):
            for extra in ("", "ab", "abc"):
                entry = apply(t, *extra)
                who, rest = head(entry)
                for early in (["a"], ["b", ("a", "b"), "c"]):
                    prefix = apply("h", *early)
                    original = head(expand(entry, prefix))
                    suffix = [expand(x, prefix) for x in rest]
                    if who == "y":
                        assert original == ("h", early + suffix)
                        matches += 1
                        copied += int(suffix != rest)
                        if suffix != rest and list(parts(t)).count("y") == 1:
                            duplicated += 1
                    else:
                        assert original == (who, suffix)
                    seen += 1
    assert 0 < duplicated < copied
    return {"comparisons": seen, "selected": matches, "selected_with_copy": copied,
            "single_occurrence_duplicated": duplicated}


def examples(mode):
    # Two infinite calls. Supply a fresh name on each round only in the first.
    for immediate in (False, True):
        new = app("r", "r", "v")
        child = app(new, "y") if immediate else new
        d = lam("rvy", app("y", child, child))
        base = app(d, d, "v")
        for i in range(18):
            tag = "y" if immediate else f"y{i}"
            child = app(base, tag) if immediate else base
            assert supply(supply(supply(d, d), "v"), tag) == app(tag, child, child)

    # The two paths of a finite private read. Use an older public
    # input with two operands, then select the first one before continuing.
    f = lam("vuw", app("u", "v", "w"))
    m = E(E(I, f), app(K, omega))
    public = lam("abc", app("c", "a", "b"))
    call = app(Z, "v", public, I, K)
    path(gate(call, mode, m, K), "v")
    path(gate(call, mode, m, app(K, I)), app(omega, public, I, K))

    # A partial I, a bare K, and K G before a discarded final name.
    for a, b, xs in [(I, app(S, K, K), "x"),
                     (K, lam("xy", "x"), "xy"),
                     (app(K, I), lam("x", app(K, I, "x")), "x")]:
        assert a != b
        m = E(E(I, a), b)
        wanted = I if a == app(K, I) else "x"
        for sel in (K, app(K, I)):
            path(gate(app(Z, *xs), mode, m, sel), wanted)
    return 18 * 2


def sheltered():
    # One live reply has a genuinely repeated private argument hidden below Ω.
    f = lam("vy", app("y", app(omega, app("v", "v"))))
    raw = supply(supply(f, I), "y")
    assert raw == app("y", app(omega, app(I, I)))
    assert root(app(I, I)) == I
    # A new name on each call and a growing private argument.
    d = lam("rvy", app("y", app("r", "r", app(K, "v"))))
    v = I
    for i in range(18):
        tag = f"y{i}"
        answer = supply(supply(supply(d, d), v), tag)
        v = app(K, v)
        assert answer == app(tag, app(d, d, v))


def check():
    counts = packed()
    for mode in (0, 1):
        counts[f"targets_arity_{mode}"] = sum(visits(mode, q) for q in (1, 2, 3))
        counts[f"calls_arity_{mode}"] = examples(mode)
    sheltered()
    return {"status": "PASS", "summary": "Fixed-pattern paths, private read, "
            "partial heads and served prefixes matched.", **counts}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
