# Evidence for the restricted switches on 14 December 2026

[Issue 104](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/104) · Base af08a34a2eb6ed0832f3c367c46f70b5b1f9fad5. Independent readings here are by separate Codex agents. No human referee or publication review is claimed.

## Candidate testing

Two readers independently checked [C104](../research/claims/C104.md) in the initial version using positions along a head computation. Both verified the bracket paths, the effect of unchosen and independently chosen copies, containment of hidden terms, the case of the first search failing, all positive counts and the fixed order of quantifiers. One reader objected that the short explanation of head standardization did not itself prove termination after duplication. The revised proof works directly with all reducts. It needs no head standardization. It changes the final normal atom in the tests from I to S to match the upstream payload.

The second reader checked that revision and [RightSlot](../weak/RightSlot.lean) against the definitions of payload, Pending, Dev.strip, Shield.Dark and Dark.split. Pending counts the operands strictly to the right, so the argument of interest has index 1. The reader confirmed the common cutoff for all positions, the assumption of a path to a dark prefix with trailing F I I and the use of the exact projected endpoint. The proof of the classification is ordinary mathematics. The upper bound and the search machine are inherited from C023 and the construction in §§4 and 20 of the switch paper. The negative result does not assert finiteness of arbitrary outputs from a rejected source.

The enclosing K (K Ω) is important. The shorter prefix K Ω can itself be hidden. The literal Z at the end of Dq ensures the displayed operand cannot disappear into a closed ordinary branch even on an ordinary target. All data copies may reduce independently.

Run the following in the dedicated checkout, with Lean 4.36.0 on PATH.

```sh
./weak/verify-right-slot.sh
```

[Focused output](../results/right-slot.log). The script pins Peng's upstream revision 075d307f1acc50eb6585c66221867a56ddab7cd6 and builds the local dependencies with one Lean thread. The two declarations use only propext, Classical.choice and Quot.sound. This is a focused Lean elaboration and axiom inventory. It leaves the existing four-symbol export and dual-kernel audit unchanged. The machine-to-source reduction, data enumeration, endpoint projection and hierarchy conclusion have not been formalized as a single theorem.

## Previous work

Rechecked [Statman's question](https://tlca.di.unito.it/opltlca/problem10.pdf), the [RTA version](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/54.html), [Peng's preprint listing](https://hexagonmath.org/search?per_page=100&subject=cs.LO) and the pinned [formal development](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Development.lean). Direct web access to Peng's PDF failed on this check. See the [source record](../sources/README.md) for its earlier verification. Peng settled the historical problem. C023 and C034 let other rows vary. C032 supplies the particular switch here. A limited web search for uniform generators, weak SKI, Statman, Peng, candidate testing and arithmetical complexity did not locate this fixed-program statement. No priority inference follows.
