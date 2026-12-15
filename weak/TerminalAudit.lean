import TerminalCandidate
import TerminalControls
import TerminalConcrete
import TerminalEvaluator
import TerminalMatrixControls
import RightSlot

/-! The first 29 roots cover the two-command reduction and two ordinary
    position lemmas of the separate fixed-M result. -/
#print axioms Terminal.row_code
#print axioms Terminal.finite_fibres_iff
#print axioms Terminal.Output.compile_run
#print axioms Terminal.evaluator_run
#print axioms Terminal.decoder_run
#print axioms Terminal.terminal
#print axioms Terminal.rare
#print axioms Terminal.factor
#print axioms Terminal.commute
#print axioms Terminal.length_bound
#print axioms Terminal.no_link
#print axioms Terminal.segment
#print axioms Terminal.simulation
#print axioms Terminal.exits
#print axioms Terminal.literal
#print axioms Terminal.visible_bound
#print axioms Terminal.expansion_bound
#print axioms Terminal.closed
#print axioms Terminal.bounded
#print axioms Terminal.negative
#print axioms Terminal.positive
#print axioms Terminal.equivalences
#print axioms Terminal.everyCount
#print axioms Terminal.legal
#print axioms Terminal.produce
#print axioms Terminal.sameSource
#print axioms Terminal.testing

#print axioms RightSlot.persist
#print axioms RightSlot.darkTail

/- Local extraction, a necessary letter and two concrete machines. -/
#print axioms Presentation.Choice.Four.oneMarkerAtK
#print axioms Terminal.OneInput.compare
#print axioms Terminal.checked_unique
#print axioms Terminal.finite_fibre
#print axioms Terminal.finite_markers_at
#print axioms Terminal.Reads.unique
#print axioms Terminal.partial_in_pattern
#print axioms Terminal.needs_S
#print axioms Terminal.pattern_fibre
#print axioms Terminal.pattern_row
#print axioms Terminal.success_on
#print axioms Terminal.Controls.rejects
#print axioms Terminal.Controls.accepts

#print axioms Terminal.Coding.formula
#print axioms Terminal.Coding.unpair_pair
#print axioms Terminal.Coding.pair_unpair
#print axioms Terminal.Coding.examples
#print axioms Terminal.Column.first_run
#print axioms Terminal.Column.tail_run
#print axioms Terminal.Column.column_run
#print axioms Terminal.Concrete.legal
#print axioms Terminal.Concrete.existence
#print axioms Terminal.Concrete.counts
#print axioms Terminal.Concrete.fixed
#print axioms Terminal.Concrete.test

#print axioms Terminal.Prim.prec_zero
#print axioms Terminal.Prim.prec_succ
#print axioms Terminal.Prim.code_closed
#print axioms Terminal.Prim.code_run
#print axioms Terminal.Prim.choose_run
#print axioms Terminal.Prim.before_iff
#print axioms Terminal.Prim.through_iff
#print axioms Terminal.Prim.someThrough_iff
#print axioms Terminal.Prim.covered_iff
#print axioms Terminal.Prim.leastBound_iff
#print axioms Terminal.Prim.rowZero_iff
#print axioms Terminal.Matrix.worker_closed
#print axioms Terminal.Matrix.evaluator_closed
#print axioms Terminal.Matrix.select
#print axioms Terminal.Matrix.computes

#print axioms Terminal.pattern_fibre_of
#print axioms Terminal.pattern_row_of
#print axioms Terminal.Matrix.assemble
#print axioms Terminal.Matrix.reduction
#print axioms Terminal.Matrix.existence
#print axioms Terminal.Matrix.everyCount
#print axioms Terminal.Matrix.fixedSource
#print axioms Terminal.Matrix.testing
#print axioms Terminal.Matrix.read
#print axioms Terminal.Matrix.RowReduction.uniqueRow
#print axioms Terminal.Matrix.Controls.accepts
#print axioms Terminal.Matrix.Controls.switches
#print axioms Terminal.Matrix.Controls.rejects
#print axioms Terminal.Matrix.Controls.missed
#print axioms Terminal.Matrix.Controls.nonzero
#print axioms Terminal.Matrix.Controls.parameter
#print axioms Terminal.Matrix.Controls.boundary
