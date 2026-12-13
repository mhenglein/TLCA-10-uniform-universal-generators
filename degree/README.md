# The degree of uniform generation

**Theorem.** For finite combinator systems with competing rules, three existence tests are Σ⁰₃-complete under computable many-one reductions. Ask for **one hole**, for **some positive count** chosen with the witness, or for **exactly h holes** for any prescribed h ≥ 1. All have Turing degree 0‴. Checking a supplied source and pattern is Π⁰₂-complete, of degree 0″.

A many-one reduction is a computable map preserving yes and no answers. Completeness means membership in the class and a reduction from every problem in it.

Hardness holds on a fixed finite alphabet with arities 1 to 4. No rule duplicates an argument. Only a string of nested zero constructors in one deterministic rule body varies. Both rows that offer choices are fixed.

**Idea.** A printer can build any tree, but each operation leaves a token beside the output. A machine must signal once per token and once more to finish. Choosing its input i leaves i permanent symbols. A fixed pattern bounds this visible record on targets made of just one special atom. Even an arbitrary source cannot escape that bound.

**Problem.** Trees consist of symbols, optional free variables and binary application, written left associatively. A closed tree has no variables. All applications are legal. Arity only controls rule matching. Each symbol F has one arity k and a finite list of bodies, possibly empty. At any position replace F x₁ … xₖ by any listed body with the actual trees substituted for its distinct formal parameters. Bodies use only parameters, symbols and application. Each choice is local. Write →* for a finite sequence, possibly empty.

Find a source X and a pattern C with the required number of holes such that X →* C[t] for **every closed tree** t. Every hole receives the same literal t, even if reducible. We allow variables in X and the fixed parts of C. Requiring closed witnesses and a proper application pattern preserves the degrees. Our positive witnesses satisfy both restrictions and our impossibility proof allows all witnesses.

**Upper bound.** Code lists by length and trees in prefix order with distinct tags. Validate the table and the witness, then test

    ∃ (X,C)   ∀ t   ∃ d   [d records X →* C[t]].

A certificate d lists addresses and rule numbers. Execute it and compare trees. This test is decidable. Ignore invalid target codes and reject invalid inputs. A supplied pair removes the first quantifier. Code paths of length zero too. This gives both upper bounds.

[Statman’s question](https://tlca.di.unito.it/opltlca/problem10.pdf) inspired this variant. [Peng, p. 2, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) ruled out generators for weak SK and SKI and gave one for lambda β and βη. Lean checks the program-to-table equivalences and the varying row. The coding, controller construction and hierarchy arguments are ordinary proofs.

[Full proof and compiler](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/c9932f04a4ae92ea3840c1ebec95ba51c4ac7707/degree/details.md)  ·  [Finite systems and holes](../weak/Choice.lean#L8-L50)  ·  [Main equivalences](../weak/RowResult.lean#L41-L96)

---

## 2. A printer with a visible input

A deterministic program has finite control and two binary stacks. It starts in state s with i zeros on the active stack and the other empty. The program runs indefinitely. A silent loop can replace a halt. Each instruction specifies the next state, branching on empty, 0 or 1 for a pop. A pulse leaves both stacks unchanged. Call i productive if finite runs from i have unbounded pulse counts. We prove that the table below admits a generator exactly when some i is productive.

Use inert symbols B, D, H, U with empty rule lists and arity one. All other arities are given by the left sides. The printer E can push **any** symbol a of the table, including itself and all helpers. Here are its rules and the stack operations. Vertical bars separate alternatives. Dots separate rules. Qq is one symbol.

    E w y → E (P w) (Cell a y)  |  E (P w) (y Join)  |  D (A w N) (y Top)

    Cell x y f → f x y    ·    Join a y → y (Take a)    ·    Take a b y → Cell (b a) y

    Top x y → x    ·    A w r → H (A w (Z r))  |  Qₛ r N w

Here r is the active stack, l the other, w the counter and y the printer stack. The machine stack constructors are N, Z and O for empty, zero and one. The token constructors are P and V. Write Lb = Z for bit 0 and O for bit 1. The remaining helper rules are

    N e f g → e    ·    Z r e f g → f r    ·    O r e f g → g r    ·    P w f → f w    ·    V f → U.

For Qq r l w use the body for its instruction, with destination j or destinations e, f, g. Here Z^k r means k nested zero constructors, written out in full.

    swap ↦ Qj l r w    ·    push b ↦ Qj (Lb r) l w    ·    pad k ↦ Qj (Z^k r) l w

    pop ↦ r (Qe N) Qf Qg l w    ·    pulse ↦ w (Qj r l)

These are finite lists for the 15 displayed helper and inert symbols and one symbol per state. Each parameter occurs at most once per alternative. At fixed control, the list of printable symbols stays fixed too.

**Example.** Start at E V U. Push B, push E, then join. Two cell pops give Cell (B E) U, with counter P (P (P V)). Finish and choose i = 2 by taking the first A rule twice. This gives D (H (H (Qₛ (Z (Z N)) N (P (P (P V)))))) (B E) after selecting the state and extracting the top. Four pulses suffice to reach D (H (H U)) (B E). The last pulse applies V.

**Why the input must remain visible.** A program can repeatedly pop a zero and pulse, then keep popping on empty without a pulse. Its input i provides exactly i pulses. If A could increment without leaving H, that program could pay for any requested tree by picking a new input each time. Here the resulting context would depend on the tree.

[Instructions and steps](../weak/Row.lean)  ·  [Complete finite table and correspondence](../weak/RowTable.lean)  ·  [Printer](../weak/RowPrint.lean)

---

## 3. Why arbitrary sources cannot cheat

**Sufficiency.** By induction on t, the printer can put t on any stack. Push an atom directly. For a b, build a, then b, then join. Leave t untouched throughout, even when it is a saturated printer. Each join uses Cell, Join, Cell, Take in order. Finishing exposes the top via Cell and Top. Finish after m operations and choose a productive i. Machine steps act on canonical stacks as displayed. Each of the first m pulses removes one P and the next returns U. Thus E V U reaches D (H^i U) t. For exactly h holes, take h copies of E V U in a left-associated application tree. Use the same tree of h copies of the pattern D (H^i U) □. Reduce each copy independently to the same target in its own pattern. The case h = 2 also gives hardness if repetition is mandatory.

**Necessity.** Suppose no input is productive. Count B leaves by M and all other leaves, including variables, by L. In the binary tree H x adds one leaf. Fix K. Let b bound the pulses on all inputs i ≤ K, a finite maximum. Write F = b + K.

Call w protected to depth d if w = P^d v for arbitrary v. Internal steps preserve this prefix because P needs two arguments. A guard of depth d is a reduct of A w N for such a w. While choosing, each increment leaves one inert H and adds a zero. Thus an observed guard with L ≤ K is still choosing or has started with input i ≤ K. In either case d ≤ F. The guard is the first argument of inert D, never a function applied to the output.

To prove d ≤ F, observe that all d tokens remain while choosing. After starting we only need to consider d > b. After h completed pulses the counter retains d − h protected layers. Indeed, canonical stack data have no steps. A pop exposes just the indicated stack selection before resuming. The other non-pulse instructions jump directly. At a pulse, h + 1 ≤ b because this instruction already occurs in the program run. The exposed term is P u (Qj r l). Its state continuation has no step, so it can only resume with u or reduce inside u. One protected layer disappears exactly when the outer redex contracts. This proves the invariant by induction, even when the path stops mid-instruction. Thus L ≥ d − b.

**Cost.** Give B cost one, other leaves zero, and add at applications. Allow a discount at E w y if w is protected to depth d, or at D w y if w is a guard of depth d. If w and y have costs a and c, allow any nonnegative cost k with a + c ≤ k + d there. This defines possible costs inductively. Initially M is always possible by ignoring all discounts. A term can have several possible costs. We need only one cost derivation at each stage, and we never assume the starting term came from the printer.

**A hostile example.** At a pop state, forge the active stack r = Top (Top (Top (Top (Top U)))). The body applies r to five arguments, the last being w. Five Top steps erase all five, including the entire counter. So a bound for arbitrary machine configurations would fail. We apply the pulse estimate only to guards starting at A w N. Forged states elsewhere must still obey the cost rules.

[Partial executions](../weak/RowStage.lean)  ·  [Guards](../weak/RowGuard.lean)  ·  [Cost rules](../weak/RowCost.lean#L18-L56)

---

## 4. Preservation and completeness

**After any step some cost no larger is possible.** Induct on the cost derivation. Child steps use induction. Protection and the guard property persist. At a root rule, proper function prefixes of its left side are too short for any discount. So each actual argument has its own cost, with only a possible outer E discount. Every rule except E uses each argument at most once and adds no B. Only an E push of B creates one. This covers forged machine states and erasure. On E, start at depth zero if needed. A push or join adds at most one B and increases the depth by one. Finishing converts protection to a guard of the same depth. An enclosing contraction can carry or discard a discounted subtree as an argument. It cannot split it as a proper function prefix.

For L ≤ K any possible cost k gives M ≤ k + F L. Induct on costs. Ordinary sums add. At each discount the head E or D contributes its own non-B leaf and d ≤ F, by protection or the guard bound. Consequently any reduct y of X with L(y) ≤ K has

    M(y) ≤ M(X) + F K.

Fill all holes with the same tree made solely of B. With K the fixed non-B count, this exceeds the bound for large trees. In fact the proof used only inputs up to K, so success implies [a productive i ≤ K](../weak/DegreeBound.lean).

**Hardness.** Fix a Σ⁰₃-complete predicate ∃i ∀j ∃s R(e,i,j,s) with decidable R. A fixed controller on i zeros pushes 1, then pads e zeros. It now reads e and i separated by a one. The two header states are never revisited. For j = 0,1,… search s in order, pulse once on success and then advance j. Thus i is productive exactly when its row holds.

Two stacks implement this algorithm. Move the input to the spare stack, then back in fixed-width tape-symbol blocks. Keep the current cell and right tail on the active stack, reversed left tape on the other. Pop to read, taking blank on underflow. Moving right pushes the written block left. Moving left pushes it right and transfers one left block above it. Swaps access either side. Finite control reads whole blocks and pushes bits in reverse order. Only successful searches insert a pulse. Only the pad length depends on e. Writing out this rule is computable.

For a Π⁰₂-complete predicate ∀j ∃s S(e,j,s) with decidable S, ignore i. Either every row works or none does. To use a single fixed control for both reductions, put 2e or 2e + 1 in the pad instruction. Use parity to select which search to run. For the odd case supply X = E V U and C = D U □, or their h copies as on page 3. On success input zero works. On failure no input is productive, excluding even an arbitrary pair. [Post’s theorem](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68) gives the degrees.

**No computable bound on minimum pattern size.** A total computable bound on a size dominating K would bound the least productive input on every positive instance. For every b ask whether some input in that range gives more than b pulses in a finite run. The finite maximum argument makes this equivalent to success, giving a Π⁰₂ test in contradiction to strictness.

[Cost proof](../weak/RowCost.lean#L85-L227)  ·  [Fixed rows](../weak/RowFixed.lean)  ·  [Controls](../weak/RowChecks.lean)  ·  [Two stacks](https://courses.cs.cornell.edu/cs4820/2025fa/handouts/turingm.pdf#page=12)
