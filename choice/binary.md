# Exactly two tables require repeated holes

Use two **named** nullary symbols A and B. Each rule replaces a symbol by one symbol or an ordered pair of symbols. Ignore duplicate alternatives, rule order and the identity rules A → A and B → B. These changes preserve all paths up to repetition. Each head now has five optional alternatives. There are 2¹⁰ = 1,024 tables, including empty rows. We keep the two names distinct throughout the count.

| Strongest form available | Tables |
| --- | ---: |
| A closed generator reaches every target directly | 639 |
| A single hole works, direct generation fails | 79 |
| Repeated holes work, one hole fails | 2 |
| Even repeated holes fail | 304 |

The two exceptional tables are the same up to swapping A and B.

    A → AA or BB
    B → AB or BA

The four rows above are disjoint. Direct generation implies one-hole generation by adding a sibling, and one hole is allowed in the repeated-hole question.

## Why every target must occur from some symbol

The [ground source lemma](../weak/ChoiceGround.lean#L80-L113) lets us descend from any successful source to a symbol. The pattern at that symbol still contains a hole. Every subtree of a reduct of a symbol is itself reachable from some symbol. Indeed, an application starts with a pair of symbols after zero or more atomic steps. Its children then evolve independently, so descend into that pair to prove the assertion by induction on the address. This uses the two-leaf restriction. Consequently a single tree unreachable from either symbol rules out every fixed pattern.

## Count by the atomic rules

**Both directions.** If A → B and B → A, either symbol reaches both atoms. Any available pair rule allows a split followed by two independent copies of the same construction. Without a split no application is reachable from a symbol. Of the 256 choices for the eight pair rules, 255 give direct generation.

**One direction.** By symmetry assume A → B only. Both atoms are reachable from A. If either row contains AA then A can reach AA and hence all trees. Otherwise even the tree AA is unreachable from a symbol. Its first exposed pair would have to be AA, since B cannot reach A. Out of 256 choices, 64 omit both AA alternatives. The two directions contribute 2 × 192 = 384 direct generators, counting tables.

**No direction.** No source reaches both atoms. An application never loses its root and no symbol can change to the other atom. Each of the four pairs must therefore occur as a body for some symbol, since no child could change into a different atom. If all four occur, every tree can be generated from at least one symbol. Choose a source for each child by induction, then a parent that produces that ordered pair. Each pair has three nonempty choices of parent sets, giving 3⁴ = 81 tables.

Arrange the parent sets in a two-by-two square indexed by the two children. If two cells in one row have a common parent, this parent reaches c t for every t, with c the fixed left child. Use the appropriate right child source for t. A column works in the same way for t c. In the remaining squares, neighbors must have disjoint nonempty parent sets. With just two symbols this forces singleton entries and alternating labels. There are exactly two such squares.

For the square displayed above, a tree is reached from A if its number of B leaves is even and from B if odd. Induct on the tree, splitting according to whether child parities agree. Hence A reaches t t for every t. The rules preserve the parity of the B count even when a source contains variables. In a one-hole pattern substituting A or B changes it. No one source can reach both outputs. Swapping names proves the other case. This leaves 81 − 2 = 79 tables with exactly the one-hole advantage. The remainder is 1,024 − 639 − 79 − 2 = 304 failures.

## Check

Run `python3 -B choice/check_binary.py` from the repository root with Python 3.10 or later. It compares the direct cases with [profile saturation](ground.md) on each of the 1,024 tables, without a target cutoff. The count is an ordinary proof. The [Lean examples](../weak/ChoiceGroundChecks.lean) cover the displayed square and a one-hole example. The [general test](README.md) also allows deeper finite bodies.
