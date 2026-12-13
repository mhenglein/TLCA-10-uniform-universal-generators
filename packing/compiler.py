"""Compile two-stack instructions to explicit affine four-symbol rows.

An application is a pair. A right-side variable is its argument name.
Lowercase names in local expressions disappear during abstraction.
"""
from functools import reduce

B, K, E, U = "BKEU"


def app(f, *args):
    return reduce(lambda a, b: (a, b), args, f)


I = app(U, (K, K), K, K, K)
J = app(U, (K, (K, K)), K)
P = app(U, (K, J), I, I)
F, V = (B, K), (K, I)


def occurs(x, t):
    if isinstance(t, str):
        return t == x
    return occurs(x, t[0]) or occurs(x, t[1])


def abstract(x, t):
    if t == x:
        return I
    if not occurs(x, t):
        return K, t
    f, a = t
    if occurs(x, a):
        if occurs(x, f):
            raise ValueError("multiple uses of a parameter")
        return app(U, (K, (J, (J, f))), abstract(x, a), K, K)
    return app(U, (K, J), abstract(x, f), (K, a), K)


def lam(variables, t):
    for x in reversed(variables.split()):
        t = abstract(x, t)
    return t


def lookup(i, n):
    if not 0 <= i < n:
        raise ValueError("unknown program label")
    names = [f"s{j}" for j in range(n)]
    sel = lam(" ".join(names), names[i])
    return app(U, lam("v a b c", ("v", sel)), K, K, K, K)


CELL = lam("a y f", app("f", "a", "y"))
TAKE = lam("a b y", app(CELL, ("b", "a"), "y"))
JOIN = lam("a y", ("y", (TAKE, "a")))
TOP = lam("a y", "a")
N = lam("e f g", "e")
Z = lam("r e f g", ("f", "r"))
O = lam("r e f g", ("g", "r"))


def table(program):
    """The program is a nonempty list of tuples starting at index 0."""
    if not program:
        raise ValueError("missing start")
    size = len(program) + 1
    chooser = lookup(0, size)

    def state(j):
        if type(j) is not int or not 0 <= j < len(program):
            raise ValueError("bad destination")
        return lookup(j + 1, size)

    def instruction(op):
        match op:
            case ("swap", j):
                t = app(state(j), "l", "r", "w")
            case ("push", bit, j) if bit in (0, 1):
                t = app(state(j), ((Z, O)[bit], "r"), "l", "w")
            case ("pop", e, f, g):
                t = app("r", (state(e), N), state(f), state(g), "l", "w")
            case ("signal", j):
                t = ("w", app(state(j), "r", "l"))
            case _:
                raise ValueError("invalid instruction")
        return lam("r l w", t)

    states = [instruction(op) for op in program]
    choices = [lam("w r", (F, app(chooser, "w", (Z, "r")))),
               lam("w r", app(state(0), "r", N, "w"))]
    libs = [lam("s", app("s", choose, *states)) for choose in choices]
    pushes = [app(E, (P, "w"), app(CELL, a, "y")) for a in (B, K, E, U)]
    join = app(E, (P, "w"), ("y", JOIN))
    finish = app(F, app(chooser, "w", N), ("y", TOP))
    return {
        B: ("x", []),
        K: ("xy", ["x"]),
        E: ("wy", pushes + [join, finish]),
        U: ("tlgbc", [app("t", lib, ("l", "c"), ("g", "b"), K) for lib in libs]),
    }
