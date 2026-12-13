"""Exact finite saturation for nullary combinators. Read a JSON rule table on stdin."""
import json
import sys


def closure(seeds, combine):
    """Close under a binary operation. Keep one syntax witness per value."""
    terms = {}
    todo = []

    def add(value, witness):
        if value not in terms:
            terms[value] = witness
            todo.append(value)

    for value, witness in seeds:
        add(value, witness)
    i = 0
    while i < len(todo):
        x = todo[i]
        # Visit each ordered pair when its later entry leaves the queue.
        for j in range(i + 1):
            y = todo[j]
            add(combine(x, y), (terms[x], terms[y]))
            if i != j:
                add(combine(y, x), (terms[y], terms[x]))
        i += 1
    return terms


class Algebra:
    def __init__(self, rules):
        if not isinstance(rules, list) or not all(isinstance(row, list) for row in rules):
            raise ValueError("Expected a list of rows")
        self.symbols = range(len(rules))
        self.pool = set(self.symbols)
        self.parents = {}

        def read(t):
            if type(t) is int and t in self.symbols:
                return t
            if isinstance(t, list) and len(t) == 2:
                tree = (read(t[0]), read(t[1]))
                self.pool.add(tree)
                return tree
            raise ValueError("Expected a symbol index or a pair of trees")

        for j, row in enumerate(rules):
            for body in row:
                self.parents.setdefault(read(body), set()).add(j)
        self.apps = [t for t in self.pool if isinstance(t, tuple)]
        self.profiles = closure(((self.inverse([j]), j) for j in self.symbols), self.join)

    def inverse(self, sources):
        seen = set(sources)
        todo = list(seen)
        while todo:
            for j in self.parents.get(todo.pop(), ()):
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return frozenset(seen)

    def join(self, x, y):
        return self.inverse(t for t in self.apps if t[0] in x and t[1] in y)

    def actions(self):
        domain = tuple(self.profiles)
        seeds = [((1, domain), None)]
        seeds.extend(((0, (x,) * len(domain)), t) for x, t in self.profiles.items())
        table = {(x, y): self.join(x, y) for x in domain for y in domain}

        def combine(left, right):
            h, xs = left
            k, ys = right
            return min(2, h + k), tuple(table[x, y] for x, y in zip(xs, ys, strict=True))

        return closure(seeds, combine)


def classify(rules):
    """Return witnesses, or null for each impossible form of generation."""
    alg = Algebra(rules)
    if not alg.symbols:
        vacuous = {"source": ["x", "x"], "pattern": [None, "x"]}
        return {"bare": None, "single": vacuous, "uniform": vacuous}

    bare = next((j for j in alg.symbols if all(j in x for x in alg.profiles)), None)
    if bare is not None:
        proper = {"source": [bare, 0], "pattern": [None, 0]}
        return {"bare": bare, "single": proper, "uniform": proper}
    found = {"bare": None, "single": None, "uniform": None}
    for (count, images), context in alg.actions().items():
        if count == 0:
            continue
        j = next((j for j in alg.symbols if all(j in x for x in images)), None)
        if j is not None:
            witness = {"source": j, "pattern": context}
            if count == 1:
                found["single"] = found["uniform"] = witness
                break
            if found["uniform"] is None:
                found["uniform"] = witness
    return found


if __name__ == "__main__":
    print(json.dumps(classify(json.load(sys.stdin)), indent=2))
