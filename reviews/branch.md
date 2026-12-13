# Branching proof review

13 December 2026. An independent AI reader reconstructed the [argument](../lambda/branch.pdf) before checking the two Lean files against Peng's pinned definitions. This is an internal review.

- The three choices use ordinary reduction. Earlier and later calls can be erased separately. The application case pushes the function before the argument. The join preserves the outer application even when it becomes a redex.
- The reader requested the explicit reduction of all skipped function copies to Z. The text now includes it.
- The level bound counts SK nodes and one read. Terms can grow exponentially. The witness is closed, the hole is unique, and the context is fixed outside the target quantifier.
- Branch.cycle uses Peng's reduction infrastructure and compile_red. Branch.both additionally uses the general recurrence implication recurrent_of_dev. The development of the new term returns by direct contraction. The beta-eta path embeds beta steps only.

No mathematical objection remained. This is a different construction on a shared library. The [audit](../results/branch.log) records the named statements' axiom dependencies and exported proof checks.
