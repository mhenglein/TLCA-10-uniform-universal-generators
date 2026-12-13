"""Replay the finite head identities of C061, with still-unused trailing inputs."""
import json
from check_spines import apply, bracket, normal, peel, step
from check_filter import d


def head_path(term, count, suffix=()):
    for _ in range(count):
        if suffix:
            assert peel(term)[1][-len(suffix):] == list(suffix)
        term = step(term)
        assert term is not None
    return term


def instantiate(term, env):
    if isinstance(term, str):
        return env.get(term, term)
    return (instantiate(term[0], env), instantiate(term[1], env))


def identities():
    term = apply(d, "r", "f", "s", "x")
    first = head_path(term, 160)
    h, (u, v, t) = peel(first)
    assert h == "r" and step(first) is None
    assert head_path(u, 40) == "r"
    assert head_path(v, 38) == "f"
    assert normal(t) == ("x", ("f", "s"))
    # The delayed trees still mention the old state in discarded arguments.
    assert "s" in str(u) and "s" in str(v)
    return u, v, t


def boundaries(templates, inputs):
    r, f, s = d, ("K", "I"), "I"
    for i, x in enumerate(inputs):
        rest = inputs[i + 1:]
        env = dict(r=r, f=f, s=s, x=x)
        u, v, t = (instantiate(q, env) for q in templates)
        start = apply(d, r, f, s, x, *rest)
        # Each past update adds 40 head steps to the delayed first argument.
        outer = head_path(start, 160, rest)
        assert outer == apply(r, u, v, t, *rest)
        assert head_path(outer, 40 * i, rest) == apply(d, u, v, t, *rest)
        assert head_path(v, 38 * (i + 1)) == ("K", "I")
        r, f, s = u, v, t


def decode():
    for n in range(5):
        # F v = v v ... v (n arguments). Earlier applications may be reducible.
        f = bracket("y", apply("y", *(["y"] * n)))
        payload = "z"
        for _ in range(n):
            payload = ("K", payload)
        assert normal((f, payload)) == "z"


if __name__ == "__main__":
    templates = identities()
    boundaries(templates, ("a", ("I", "b"), "c", "d", "e"))
    decode()
    print(json.dumps({"status": "PASS", "head_lengths": [160, 40, 38],
                      "boundaries": 5, "decoders": 5,
                      "summary": "Delayed head paths, unused suffixes and decoder controls matched."}))
