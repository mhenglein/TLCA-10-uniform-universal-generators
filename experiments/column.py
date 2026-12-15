"""E114. Read the Lean table and compare stack output with integer arithmetic."""
import json
from pathlib import Path
import re

LIMIT = 32768
SIZE = 1024
FILE = Path(__file__).resolve().parents[1] / "weak" / "TerminalColumn.lean"


def instruction(line, tail):
    """Only accept the literal forms used in the table."""
    switch = re.fullmatch(r"if tailOnly then (.+) else (.+)", line)
    if switch:
        line = switch[1 if tail else 2]
    if line == ".halt false":
        return ("halt",)
    match = re.fullmatch(r"\.swap (\d+)", line)
    if match:
        return "swap", int(match[1])
    match = re.fullmatch(r"\.push (\d+) (\d+)", line)
    if match:
        return "push", int(match[1]), int(match[2])
    match = re.fullmatch(r"\.pop (\d+) \(fun _ => (\d+)\)", line)
    if match:
        return "pop", int(match[1]), int(match[2]), int(match[2])
    match = re.fullmatch(r"\.pop (\d+) \(fun a => if a = 0 then (\d+) else (\d+)\)", line)
    if match:
        return "pop", *map(int, match.groups())
    raise ValueError(line)


def read():
    src = FILE.read_text(encoding="utf-8")
    rows = src.split("match i.val with\n", 1)[1].split("\n\n", 1)[0].splitlines()
    for i, line in enumerate(rows):
        key = str(i) if i < 23 else "_"
        if not line.startswith(f"  | {key} => "):
            raise ValueError(line)
    codes = re.findall(r"def (\w+) : Code := ⟨24,table (true|false),(\d+)⟩", src)
    if len(rows) != 24 or sorted(c[0] for c in codes) != ["column", "row", "tail"]:
        raise ValueError("Unexpected program shape")
    return {
        name: (int(start), [instruction(s.split(" => ", 1)[1], b == "true") for s in rows])
        for name, b, start in codes
    }


def execute(code, n, seen):
    pc, ops = code
    left, right = [], [0] * n
    for steps in range(1, LIMIT + 1):
        seen.add(pc)
        op = ops[pc]
        if op[0] == "halt":
            if any(right):
                raise ValueError("non-unary output")
            return len(right), steps
        if op[0] == "swap":
            left, right = right, left
            pc = op[1]
        elif op[0] == "push":
            right.append(op[1])
            pc = op[2]
        elif op[0] == "pop":
            if right:
                pc = op[2] if right.pop() == 0 else op[3]
            else:
                pc = op[1]
        else:
            raise ValueError(op)
    raise TimeoutError(f"No answer in {LIMIT} instructions on {n}")


def factor(n):
    t = n + 1
    power = t & -t
    return power.bit_length() - 1, (t // power - 1) // 2


def controls():
    # Three faults with known distinguishing inputs. Mutate in memory only.
    for name, address, command, n, expected in [
        ("tail", 6, ("halt",), 2, 1),
        ("column", 21, ("push", 1, 22), 2, 1),
        ("column", 13, ("swap", 15), 0, 0),
    ]:
        code = read()[name]
        code[1][address] = command
        try:
            out, _ = execute(code, n, set())
        except ValueError as exc:
            if str(exc) != "non-unary output":
                raise
            continue
        if out == expected:
            raise ValueError(f"Missed faulty {name} at {address}")
    print("Rejected wrong output side, changed counter digit and leftover separator")


def main():
    controls()
    programs = read()
    seen = set()
    peak = 0
    for n in range(SIZE):
        j, m = factor(n)
        k, a = factor(m)
        values = []
        for name, x in [("row", n), ("tail", n), ("column", n), ("tail", m)]:
            value, steps = execute(programs[name], x, seen)
            values.append(value)
            peak = max(peak, steps)
        if values != [j, m, k, a] or (1 << j) * (2 * ((1 << k) * (2*a + 1) - 1) + 1) != n+1:
            raise ValueError((n, values, (j, m, k, a)))
        if n in (0, 2, 6, 14, 571):
            print(f"{n} -> ({j}, {k}, {a})")
    if seen != set(range(24)):
        raise ValueError(f"Missed instructions {set(range(24)) - seen}")
    print(json.dumps({
        "status": "PASS",
        "summary": "The unary programs agree with factorization on the tested inputs.",
        "inputs": SIZE, "runs": 4 * SIZE, "addresses": len(seen),
        "peak_instructions": peak, "rejected_mutations": 3,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
