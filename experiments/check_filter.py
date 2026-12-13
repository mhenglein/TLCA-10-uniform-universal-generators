"""Unoptimized brackets, protected states and two one-step reset instructions."""
import json
from check_spines import apply, bracket, fire, peel, step

K, I, S = "KIS"
J = (K, I)
delta = apply(S, I, I)
omega = (delta, delta)
d = bracket("rfsx", apply("r", "r", "f", ("x", ("f", "s"))))


def partial(f, state):
    outer = fire(fire(fire(d, d), f), state)
    head, args = peel(outer)
    assert head == S and len(args) == 2 and step(outer) is None
    assert args[1] == apply(S, I, apply(S, (K, f), (K, state)))
    return outer


def update(f, state, x):
    prefix = apply(d, d, f)
    result = fire(partial(f, state), x)
    assert result == (prefix, (x, (f, state)))
    return result[1]


def returns(f, size):
    state = I
    seen = set()
    for _ in range(size):
        seen.add(state)
        assert step(update(f, state, J)) == I
        state = update(f, state, K)
    assert len(seen) == size
    return size


if __name__ == "__main__":
    count = sum(returns(f, 17) for f in (I, omega))
    for x in ("a", "b", K, I):
        for s in (I, (K, "s"), omega):
            y, arg = update(J, s, x)
            assert (y, step(arg)) == (x, I)
            y, arg = update(I, s, x)
            assert (y, step(arg)) == (x, s)
    assert step(update(I, I, I)) == (I, I)
    # A composite within a bracket is not compiled as an atomic literal.
    assert bracket("x", omega) != (K, omega)
    print(json.dumps({"status": "PASS", "returns": count, "updates": 24,
                      "summary": "Partial heads, protected states and both template paths matched."}))
