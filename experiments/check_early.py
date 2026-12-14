"""Controls for earlier inputs. Fail on exhaustion, even at nested visits."""
import json
from collections import Counter
from functools import lru_cache

from check_spines import apply, bracket, fire, idle, normal, parts, peel, step

if not __debug__:
    raise RuntimeError("Enable Python assertions")


@lru_cache(None)
def terms(n):
    if n == 1:
        return tuple("SKIy")
    return tuple((l, r) for i in range(1, n)
                 for l in terms(i) for r in terms(n - i))


def steps(t):
    """Every literal one-step reduction, including each redex address."""
    if not isinstance(t, tuple):
        return
    f, a = t
    head, args = peel(t)
    if len(args) == {"S": 3, "K": 2, "I": 1}.get(head):
        yield step(t)
    for u in steps(f):
        yield u, a
    for b in steps(a):
        yield f, b


def compare(x, y, fresh, future, counts, nested=False):
    h, xs = peel(idle(apply(x, *fresh)))
    if h in "SKI":
        return
    k, ys = peel(idle(apply(y, *fresh)))
    assert (h, len(xs)) == (k, len(ys))
    counts["nested_answers" if nested else "root_answers"] += 1
    for left, right in zip(xs, ys):
        counts["operand_pairs"] += 1
        for z in future:
            a, b = list(parts(left)).count(z), list(parts(right)).count(z)
            assert a == b, (x, y, z, left, right)
            if a:
                counts["positive_counts"] += 1
        if not nested:
            # Select one argument without normalizing it, then ask a fresh question.
            compare(left, right, "g", future + "g", counts, True)


def worked():
    for yes, body in [(False, apply("S", "K", "v")), (True, "v")]:
        term = bracket("vy", ("K", ("y", body)))
        partial = fire(fire(term, "v"), "y")
        assert partial == ("K", ("y", body))
        h, args = peel(idle(apply(term, "v", "y", "z")))
        assert h == "y" and len(args) == 1
        assert normal(args[0]) == body
        if yes:
            assert idle(args[0]) == "v"
        else:
            assert idle((args[0], "g")) == "g"

    # Reducing after the answer can erase an occurrence of a future name.
    raw = apply("K", "I", "z")
    assert idle(("y", raw)) == ("y", raw)
    assert ("y", "I") in steps(("y", raw)) and "z" in set(parts(raw))
    # A later argument may be ready while the first remains blocked.
    blocked = apply("y", "z", "y")
    assert peel(idle(blocked)) == ("y", ["z", "y"])
    # A left child of a link can itself be the previously supplied argument.
    assert idle(apply("K", ("y", "I"), "z")) == ("y", "I")
    assert apply("K", ("K", "I")) == fire(bracket("y", ("K", ("y", "I"))), "K")


def check():
    worked()
    counts = Counter()
    for n in range(1, 6):
        for x in terms(n):
            counts["trees"] += 1
            for y in steps(x):
                counts["prior_steps"] += 1
                for fresh in ("z", "zw", "zwf"):
                    compare(x, y, fresh, fresh, counts)
    assert min(counts[k] for k in ("root_answers", "nested_answers", "positive_counts")) > 0
    return {"status": "PASS", **counts,
            "summary": "Literal future counts and the worked examples matched."}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
