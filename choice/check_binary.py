"""Compare the elementary two-letter count with all finite saturation answers."""
from collections import Counter
from itertools import product

from ground import classify


PAIRS = list(product(range(2), repeat=2))
NAMES = ("bare", "single only", "repeated only", "impossible")


def elementary(rules):
    forward, backward = 1 in rules[0], 0 in rules[1]
    if forward and backward:
        split = any(list(pair) in row for row in rules for pair in PAIRS)
        return 0 if split else 3
    if forward or backward:
        first = 0 if forward else 1
        return 0 if any([first, first] in row for row in rules) else 3

    if any(all(list(pair) not in row for row in rules) for pair in PAIRS):
        return 3
    for row in rules:
        for i in range(2):
            if all([i, j] in row for j in range(2)) or all([j, i] in row for j in range(2)):
                return 1
    return 2


def check():
    counts = Counter()
    for bits in product((0, 1), repeat=10):
        rules = []
        for i in range(2):
            options = [1 - i] + [list(pair) for pair in PAIRS]
            rules.append([t for j, t in enumerate(options) if bits[5 * i + j]])
        category = elementary(rules)
        result = classify(rules)
        flags = tuple(result[k] is not None for k in ("bare", "single", "uniform"))
        expected = tuple(category <= j for j in range(3))
        if flags != expected:
            raise AssertionError((rules, flags, expected))
        counts[category] += 1
        if category == 2:
            print("repeated only", rules)
    totals = [counts[i] for i in range(4)]
    if totals != [639, 79, 2, 304]:
        raise AssertionError(totals)
    for name, count in zip(NAMES, totals):
        print(name, count)
    print("matched tables", sum(totals))


if __name__ == "__main__":
    check()
