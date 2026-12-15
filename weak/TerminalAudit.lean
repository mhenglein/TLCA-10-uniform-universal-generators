import TerminalCandidate
import TerminalControls
import TerminalConcrete
import TerminalEvaluator
import TerminalMatrixControls
import TerminalNormalControls
import TerminalPathControls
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

#print axioms Terminal.NormalInput.chain_spec
#print axioms Terminal.NormalInput.advance
#print axioms Terminal.NormalInput.shift
#print axioms Terminal.NormalInput.reader_closed
#print axioms Terminal.NormalInput.decode
#print axioms Terminal.NormalInput.certificate
#print axioms Terminal.NormalInput.Delays.const
#print axioms Terminal.NormalInput.Delays.app
#print axioms Terminal.NormalInput.Delays.thenRed
#print axioms Terminal.NormalInput.protect_spec
#print axioms Terminal.NormalInput.shell_normal
#print axioms Terminal.NormalInput.original
#print axioms Terminal.NormalInput.literal
#print axioms Terminal.NormalInput.normal
#print axioms Terminal.NormalInput.choose
#print axioms Terminal.NormalInput.reduction
#print axioms Terminal.NormalInput.existence
#print axioms Terminal.NormalInput.everyCount
#print axioms Terminal.NormalInput.fixedSource
#print axioms Terminal.NormalInput.fixedPair
#print axioms Terminal.NormalInput.testing
#print axioms Terminal.NormalInput.read
#print axioms Terminal.NormalInput.nodes_apps
#print axioms Terminal.NormalInput.apps_plug
#print axioms Terminal.NormalInput.chain_apps
#print axioms Terminal.NormalInput.size
#print axioms Terminal.NormalInput.injective
#print axioms Terminal.NormalInput.Controls.two
#print axioms Terminal.NormalInput.Controls.start
#print axioms Terminal.NormalInput.Controls.switches
#print axioms Terminal.NormalInput.Controls.rejects
#print axioms Terminal.NormalInput.Controls.nonzero
#print axioms Terminal.NormalInput.Controls.parameter

#print axioms Terminal.Cert.unpack_pack
#print axioms Terminal.Cert.pack_unpack
#print axioms Terminal.Cert.scan_emit
#print axioms Terminal.Cert.scan_write
#print axioms Terminal.Cert.term_encode
#print axioms Terminal.Cert.pattern_encode
#print axioms Terminal.Cert.candidate_encode
#print axioms Terminal.Cert.emit_eq
#print axioms Terminal.Cert.closed_iff
#print axioms Terminal.Cert.collect_apply
#print axioms Terminal.Cert.of_collect
#print axioms Terminal.Cert.next_iff
#print axioms Terminal.Cert.replay_sound
#print axioms Terminal.Cert.replay_iff
#print axioms Terminal.Cert.target_closed
#print axioms Terminal.Cert.target_encode
#print axioms Terminal.Cert.checkEnd_iff
#print axioms Terminal.Cert.test_iff
#print axioms Terminal.Cert.accept_iff
#print axioms Terminal.Cert.proper_iff
#print axioms Terminal.Cert.withSource_iff
#print axioms Terminal.Cert.generate_iff
#print axioms Terminal.Cert.admits_iff
#print axioms Terminal.Cert.exactly_iff
#print axioms Terminal.Cert.ordinary_iff
#print axioms Terminal.Cert.ordinary_program
#print axioms Terminal.Cert.program_number
#print axioms Terminal.Cert.canonical
#print axioms Terminal.Cert.supplied
#print axioms Terminal.Cert.fixedSource
#print axioms Terminal.Cert.existence
#print axioms Terminal.Cert.everyCount
#print axioms Terminal.Cert.lower
#print axioms Terminal.Cert.lowerSource
#print axioms Terminal.Cert.lowerAdmits
#print axioms Terminal.Cert.fixedLegal
#print axioms Terminal.Cert.lowerTest
#print axioms Terminal.Cert.Controls.branches
#print axioms Terminal.Cert.Controls.arities
#print axioms Terminal.Cert.Controls.copies
#print axioms Terminal.Cert.Controls.literal
#print axioms Terminal.Cert.Controls.separate
#print axioms Terminal.Cert.Controls.numeric
#print axioms Terminal.Cert.Controls.codes
#print axioms Terminal.Cert.Controls.digits
