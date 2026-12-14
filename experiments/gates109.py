"""Finite controls for the terminal commands of C109. Run with assertions enabled.

The raw answer check contracts exactly one head redex per iteration.
The forward path fixtures may use whole bracket substitutions.
No failed replay establishes non-reachability.
"""
from functools import lru_cache
from itertools import product
import json

from check_letters import E, I, K, S, Z, app, children, lam, omega, spine
from check_register import G, P, q0
from gates104 import gate, path, root, supply


def child(b):
    return app("r", "r", "f", "g", app(b, "w"), app("x", "q"))


body = app("c", child("f"), child("g"))
d = lam("rfgwqxc", body)
h = lam("rxc", app("c", app("r", "r"), app("r", "r")))
B = app(h, h)
partial = (lam("xc", body), lam("c", body))
arity = {I: 1, K: 2, S: 3}


def answer(u, x, c, suffix):
    """Use a separate spine list to avoid rebuilding long intermediate trees.

    Return the two untouched children, the step consuming x, that consuming
    c, and the total steps to c. Positions of steps count from zero.
    """
    head, args = spine(app(u, x, c, *suffix))
    first = second = right = None
    for i in range(32768):
        if head == c:
            assert first is not None and second is not None
            assert args[1:] == [right, *suffix]
            return args[:2], first, second, i
        assert head in arity
        count = arity[head]
        assert len(args) >= count and c in args
        if first is None:
            assert args[-len(suffix)-2:] == [x, c, *suffix]
            if x in args[:count]:
                assert head == S and args[2:] == [x, c, *suffix]
                first = i
        if second is None:
            assert args[-len(suffix)-1:] == [c, *suffix]
            if c in args[:count]:
                assert head == S and args[2:] == [c, *suffix]
                right = app(args[1], c)
                second = i
        else:
            assert args[count:][-len(suffix)-1:] == [right, *suffix]
        out = root(app(head, *args[:count]))
        assert out is not None
        head, new = spine(out)
        args = new + args[count:]
    raise AssertionError("inconclusive raw head limit")


@lru_cache(None)
def normal(t):
    """Only on symbolic administrative terms with the data and inputs inert."""
    if t not in children:
        return t
    a, b = children[t]
    u = app(normal(a), normal(b))
    v = root(u)
    return u if v is None else normal(v)


def replace(t, values):
    if t not in children:
        return values.get(t, t)
    a, b = children[t]
    return app(replace(a, values), replace(b, values))


def protected(t):
    """Find w by descending only through partial S and K applications."""
    if t == "w":
        return [()]
    head, args = spine(t)
    if (head, len(args)) not in ((S, 2), (K, 1)):
        return []
    return [(j, *rest) for j, a in enumerate(args) for rest in protected(a)]


def first_record():
    a = app(d, d, "f0", "f1", "w0", "q0")
    return app(E(E(I, a), B), K)


def raw(depth):
    # The placeholders f0,f1,w0,q0 and all supplied inputs are distinct leaves.
    addresses = [protected(p) for p in partial]
    assert all(len(a) == 2 for a in addresses)
    todo = [(first_record(), "w0", "q0", 0)]
    before = between = after = calls = 0
    while todo:
        u, w, q, i = todo.pop()
        x, c = f"x{i}", f"c{i}"
        values = dict(r=d, f="f0", g="f1", w=w, q=q, x=x)
        for t, p, paths in zip((u, app(u, x)), partial, addresses):
            checked = normal(t)
            assert checked == replace(p, values)
            for address in paths:
                a = checked
                for j in address:
                    head, args = spine(a)
                    assert (head, len(args)) in ((S, 2), (K, 1))
                    a = args[j]
                assert a == w

        result, first, second, total = answer(u, x, c, [Z, app(I, Z)])
        assert 0 < first < second < total
        # Count the point just before each primitive step, including the
        # stop at the partial S about to consume the relevant input.
        before += first + 1
        between += second - first
        after += total - second - 1
        calls += 1
        for b, sub in enumerate(result):
            nxt = app(f"f{b}", w)
            data = app(x, q)
            assert normal(sub) == replace(partial[0], dict(values, w=nxt, q=data))
            if i < depth:
                todo.append((sub, nxt, data, i+1))
    assert calls == (1 << (depth+1)) - 1
    return dict(raw_calls=calls, before_x=before, after_x_before_c=between,
                after_c=after, premature_stops=before+between+after)


# Finite fixtures. Use Church unary inputs and fold n itself as a stream index.
zero = lam("pu", "u")
V = lam("npu", app("p", app("n", "p", "u")))
J = lam("n", app(G, app("n", P, q0)))
Y = lam("rfnc", app("c", "r", "f", "n"))
C = (lam("rfn", app("r", "r", "f", app(V, "n"))),
     lam("rfn", app(omega, app("f", "n"))))
D = tuple(lam("u", app("u", c)) for c in C)
F = app(K, S)
initial = app(Y, Y, F, zero)
H = app(d, d, *D)
A = app(H, initial, zero)
M = E(E(I, A), B)
T = lam("ry", app(K, app("r", "r", app("y", V, K)), app("y", J, app(K, I))))


def repeat(f, base, n):
    for _ in range(n):
        base = app(f, base)
    return base


def fold(n, step, start):
    """Reduce a Church iterator, keeping every outer step application literal."""
    if n == 0:
        return path(app(zero, step, start), start)
    want = app(step, app(repeat(V, zero, n-1), step, start))
    path(app(repeat(V, zero, n), step, start), want)
    return app(step, fold(n-1, step, start))


def commands(depth):
    # Identity, so equal suffix lengths retain the number of initial zeros.
    test = lam("n", app("n", K, S))
    probe = lam("rfn", "n")
    seen = set()
    for size in range(depth+1):
        for word in product((0, 1), repeat=size):
            w = app(Y, Y, test, zero)
            for b in word:
                w = app(D[b], w)
            n = word.index(1) if 1 in word else size
            stack = repeat(V, zero, n)
            if n == size:
                path(w, app(Y, Y, test, stack))
                path(app(w, probe), stack)
                code = fold(n, K, S)
                visible = code
            else:
                suffix = [C[b] for b in word[n+1:]]
                path(w, app(omega, app(test, stack), *suffix))
                assert supply(test, stack) == app(stack, K, S)
                code = fold(n, K, S)
                visible = app(omega, code, *suffix)
            assert code == repeat(K, S, n)
            assert visible not in seen
            seen.add(visible)
    return len(seen)


def select(mode, call, branch):
    head, args = spine(call)
    assert head == Z and args and branch in (A, B)
    sel = K if branch == A else app(K, I)
    return path(gate(call, mode, M, sel), app(branch, *args))


def reply(program, *args):
    for a in args:
        program = supply(program, a)
    return program


def visits(mode):
    # Independent choices in the two separate copies of the same Z.
    alphabet = [K, S, I, Z]
    targets = alphabet + alphabet + [app(a, b) for a, b in product(alphabet, repeat=2)]
    y = Z
    for n, target in enumerate(targets):
        fork = reply(T, T, y)
        first, (left, right) = spine(fork)
        assert first == K and left == app(T, T, app(y, V, K))
        assert right == app(y, J, app(K, I)) and root(fork) == left
        y = children[left][1]

        reset = select(mode, y, B)
        show = select(mode, right, A)
        w, data = initial, zero
        for i in range(n+1):
            tail = [V, K] * (n-i)
            assert reset == app(B, V, K, *tail)
            assert reply(h, h, V, K) == app(K, B, B)
            reset = app(root(app(K, B, B)), *tail)

            x, c = (V, K) if i < n else (J, app(K, I))
            tail = [V, K] * (n-i-1) + [J, app(K, I)] if i < n else []
            assert show == app(H, w, data, x, c, *tail)
            out = reply(d, d, *D, w, data, x, c)
            data = app(x, data)
            options = [app(H, app(b, w), data) for b in D]
            assert out == app(c, *options)
            b = int(i == n)
            show = app(path(out, options[b]), *tail)
            w = app(D[b], w)

        stack = repeat(V, zero, n)
        assert reset == B and show == app(H, w, app(J, stack))
        path(w, app(omega, app(F, stack)))
        fixed = app(omega, root(app(F, stack)))
        assert supply(J, stack) == app(G, app(stack, P, q0))
        literal = path(app(G, fold(n, P, q0)), target)
        assert app(first, app(T, T, reset), app(H, fixed, literal)) == app(
            K, app(T, T, B), app(H, app(omega, S), target))
    return len(targets)


@lru_cache(None)
def leaves(t):
    if t not in children:
        return frozenset([t])
    a, b = children[t]
    return leaves(a) | leaves(b)


def check():
    if not __debug__:
        raise RuntimeError("This replay requires Python assertions")
    assert leaves(M) == set("SKI") and leaves(app(T, T, Z)) == set("SKIZ")
    assert gate(Z, 1, M, K) is None and gate(Z, 0, M, K) == app(M, K)
    counts = raw(4)
    counts["identity_words"] = commands(7)
    for mode in (0, 1):
        counts[f"targets_arity_{mode}"] = visits(mode)
    return {"status": "PASS", "summary": "Raw replies, protected slots, "
            "terminal suffixes and literal paths matched.", **counts}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
