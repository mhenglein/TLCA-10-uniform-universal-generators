"""Finite regression checks for the compiler lemma in details.md.

Use tuples with the top at index zero. Test the instruction macros against
direct tape operations. This does not test unbounded runs or decide generation.
"""

from itertools import product

ALPHABET = range(3)
BLANK = 2
DONE = "done"


def code(letter):
    return (letter // 2, letter % 2)


def blocks(word):
    return tuple(bit for letter in word for bit in code(letter))


def put(bits, dest):
    for bit in bits:
        dest = ("push", bit, dest)
    return dest


def swap(dest):
    return ("swap", dest)


def other(bits, dest):
    return swap(put(bits, swap(dest)))


def read(branch, prefix=()):
    if len(prefix) == 2:
        value = 2 * prefix[0] + prefix[1]
        return branch(value) if value in ALPHABET else "error"
    empty = "error" if prefix else branch(BLANK)
    return ("pop", empty, read(branch, prefix + (0,)), read(branch, prefix + (1,)))


def run(node, right, left, labels):
    pulses = 0
    for _ in range(600):
        if node == DONE:
            return right, left, pulses
        if isinstance(node, str):
            node = labels[node]
        op = node[0]
        if op == "swap":
            right, left, node = left, right, node[1]
        elif op == "push":
            right, node = (node[1],) + right, node[2]
        elif op == "pad":
            right, node = (0,) * node[1] + right, node[2]
        elif op == "pulse":
            pulses += 1
            node = node[1]
        elif op == "pop":
            if right:
                node, right = node[2 + right[0]], right[1:]
            else:
                node = node[1]
        else:
            raise ValueError(node)
    raise RuntimeError("test fragment did not finish within the regression budget")


def header(k):
    return {
        "start": ("push", 1, "pad"),
        "pad": ("pad", k, "reverse"),
        "reverse": ("pop", swap("pack"), other((0,), "reverse"), other((1,), "reverse")),
        "pack": ("pop", "orient", other(code(0), "pack"), other(code(1), "pack")),
        "orient": swap(DONE),
    }


def transition(offset, move, flag):
    def branch(a):
        written = code((a + offset) % 3)
        dest = ("pulse", DONE) if flag else DONE
        if move == "stay":
            return put(written, dest)
        if move == "right":
            return other(written, dest)
        return put(written, swap(read(lambda z: swap(put(code(z), dest)))))

    return read(branch)


def reference(right, left, offset, move, flag):
    current = right[0] if right else BLANK
    written = (current + offset) % 3
    tail = right[1:]
    if move == "right":
        return tail, (written,) + left, flag
    if move == "left":
        neighbor = left[0] if left else BLANK
        return (neighbor, written) + tail, left[1:], flag
    return (written,) + tail, left, flag


def check():
    headers = 0
    for k, i in product(range(9), repeat=2):
        raw = (0,) * k + (1,) + (0,) * i
        if run("start", (0,) * i, (), header(k)) != (blocks(raw), (), 0):
            raise AssertionError(("header", k, i))
        headers += 1

    words = [w for n in range(4) for w in product(ALPHABET, repeat=n)]
    steps = 0
    for offset, move, flag in product(ALPHABET, ("stay", "right", "left"), (0, 1)):
        node = transition(offset, move, flag)
        for right, left in product(words, repeat=2):
            r, l, pulses = reference(right, left, offset, move, flag)
            if run(node, blocks(right), blocks(left), {}) != (blocks(r), blocks(l), pulses):
                raise AssertionError((right, left, offset, move, flag))
            steps += 1
    print(f"PASS for {headers} headers and {steps} single transitions")


if __name__ == "__main__":
    check()
