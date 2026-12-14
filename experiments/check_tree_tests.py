"""Replay the two protected tree tests and the executable letters of C078."""
import json
from check_spines import apply, bracket, fire, normal, peel, step


def instantiate(term, *values):
    for v in values:
        term = fire(term, v)
    return term


def arm(term):
    head, args = peel(term)
    assert head == "S" and len(args) == 2
    return args


def protected(push, probe, initial, inputs):
    following = (push, "s")
    body = apply("K", apply("r", "r", following, (probe, following)), "p")
    d = bracket("rspx", body)
    counter = initial
    visits = 0
    for arg in inputs:
        saved = (probe, counter)
        partial = instantiate(d, d, counter, saved)
        left, right = arm(partial)
        assert right == ("K", saved)
        # Check the two specific addresses, even when K is the counter.
        guard, update = arm(left)
        assert guard == ("K", "K")
        first, second = arm(update)
        for child in (first, second):
            assert arm(arm(child)[1])[1] == ("K", counter)
        value = normal(saved)
        assert value == ("K" if visits % 2 else "I")
        assert (normal(right) == ("K", "I")) == (visits % 2 == 0)
        assert step((partial, arg)) == ((left, arg), (right, arg))
        counter = (push, counter)
        next_term = apply(d, d, counter, (probe, counter))
        body_at_arg = fire(partial, arg)
        assert body_at_arg == apply("K", next_term, saved)
        assert step(body_at_arg) == next_term
        visits += 1
    return visits


def constant(inputs):
    d = bracket("rpx", apply("K", apply("r", "r", "p"), "p"))
    for probe in (("I", "I"), ("I", "K")):
        partial = instantiate(d, d, probe)
        assert arm(partial)[1] == ("K", probe)
        for arg in inputs:
            assert step(fire(partial, arg)) == apply(d, d, probe)
    return 2 * len(inputs)


def executable(push, probe, initial, length):
    y = bracket("rsx", apply("x", "r", "s"))
    first = apply(y, y, initial)
    advance = bracket("rs", apply("r", "r", (push, "s")))
    stop = bracket("rs", (probe, "s"))
    for n in range(length):
        result = normal(apply("I", first, *([advance] * n), stop))
        assert result == ("K" if n % 2 else "I")
    return length


if __name__ == "__main__":
    # Toggle two selectors and then select a normal form as the test value.
    successor = bracket("z", apply("z", ("K", "I"), "K"))
    read = bracket("z", apply("z", "I", "K"))
    args = ["x", ("I", "y"), "S", "K", "I", ("K", "Z")]
    print(json.dumps({"status": "PASS", "clock": protected(successor, read, "K", args),
                      "return": constant(args), "executable": executable(successor, read, "K", 8),
                      "summary": "Protected arms, counter paths, reset and executable letters matched."}))
