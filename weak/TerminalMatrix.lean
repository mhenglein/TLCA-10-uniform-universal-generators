import TerminalConcrete
import TerminalReadout
import TerminalEvaluator

/-! A fixed source and a row-indexed family of patterns suffice. Conversely
    every competing source and pattern must identify a productive row. -/
namespace Terminal.Matrix
open WeakCL T Presentation.Choice Four
open Presentation (Term Pattern)
open Concrete (pattern)
open Prim (holds)
open Column (column column_run)

structure RowReduction (M : T) (R : Nat → Nat → Nat → Prop) : Prop where
  closed : M.Closed true
  produce : ∀ j, Productive R j → ∀ k,
    Once.Produces (Unary.system M) Concrete.source (pattern j k) ∧
    Once.Produces (gate M) Concrete.source (pattern j k)
  recover : ∀ {x : Term 4} {q : Pattern 4}, 0 < holes q →
    (Once.Produces (Unary.system M) x q ∨ Once.Produces (gate M) x q) →
    ∃ j, InPattern q j ∧ Productive R j

private theorem success (f : Prim 4) (e : Nat) (p : Plan)
    (words : ∀ s, stateWord p s = track D (seed (evaluator f e)) s)
    (base : p.zero = num 0) {j : Nat} (ok : Productive (holds f e) j) :
    Success p push (decoder column) (loop ⬝ payload j) := by
  intro t d
  obtain ⟨k,read⟩ := decoder_run column_run t d
  obtain ⟨n,h,c⟩ := row_code (c := Coding.codes) ok k
  refine ⟨n,?_,?_⟩
  · rw [words,← h]
    exact terminal (computes f e) n
  · have stack (m : Nat) : iterate push p.zero m = num m := by
      induction m with
      | zero => exact base
      | succ m ih => exact (congrArg (push ⬝ ·) ih).trans (next_num m)
    rw [stack]
    exact read n c

/-- Only the stored program, commands and initial stack matter here. -/
theorem assemble (f : Prim 4) (e : Nat) (p : Plan) (cmd : p.cmd = D)
    (init : p.start = seed (evaluator f e)) (base : p.zero = num 0) :
    RowReduction (program p) (holds f e) := by
  have words (s : List Bool) : stateWord p s = track D (seed (evaluator f e)) s := by
    induction s with
    | nil => exact init
    | cons b s ih => rw [stateWord,track,cmd,ih]
  refine ⟨program_closed p,?_,fun u w => pattern_row_of words (computes f e) u w⟩
  intro j ok k
  have h := (witnesses (success f e p words base ok)).2.2.2
  have both (t : Term 4) (ct : t.Closed) :=
    h (Once.bundle k (fun _ => t)) (Once.bundled k _ (fun _ => ct))
  constructor <;> intro t ct <;>
    have q := both t ct <;>
    rw [display,ctrl,cmd,← Once.fill] at q
  · exact q.2.1
  · exact q.2.2

namespace RowReduction

variable {M : T} {R : Nat → Nat → Nat → Prop} (h : RowReduction M R)
include h

theorem existence (one : Bool) :
    (Admits (Unary.system M) one ↔ ∃ j, Productive R j) ∧
    (Admits (gate M) one ↔ ∃ j, Productive R j) := by
  have back {x q} (u : 0 < holes q)
      (w : Once.Produces (Unary.system M) x q ∨ Once.Produces (gate M) x q) :
      ∃ j, Productive R j := by
    obtain ⟨j,_,p⟩ := h.recover u w
    exact ⟨j,p⟩
  have use (j : Nat) := (Concrete.legal j 0).2.1
  constructor
  · exact ⟨fun ⟨_,_,u,_,w⟩ => back u (.inl w),fun ⟨j,p⟩ =>
      ⟨_,_,(use j).symm ▸ Nat.zero_lt_one,fun _ => use j,(h.produce j p 0).1⟩⟩
  · exact ⟨fun ⟨_,_,u,_,w⟩ => back u (.inr w),fun ⟨j,p⟩ =>
      ⟨_,_,(use j).symm ▸ Nat.zero_lt_one,fun _ => use j,(h.produce j p 0).2⟩⟩

theorem counts (k : Nat) :
    (Signal.Exactly (Unary.system M) (k+1) ↔ ∃ j, Productive R j) ∧
    (Signal.Exactly (gate M) (k+1) ↔ ∃ j, Productive R j) := by
  have a := h.existence true
  exact ⟨(Once.unaryCounts _ k).2.trans a.1,(Once.gateCounts _ k).2.trans a.2⟩

theorem fixed (k : Nat) :
    ((∃ q, holes q = k+1 ∧ Once.Produces (Unary.system M) Concrete.source q)
       ↔ ∃ j, Productive R j) ∧
    ((∃ q, holes q = k+1 ∧ Once.Produces (gate M) Concrete.source q)
       ↔ ∃ j, Productive R j) := by
  have a := h.counts k
  exact ⟨⟨fun ⟨_,l,w⟩ => a.1.mp ⟨_,_,l,w⟩,
          fun ⟨j,p⟩ => ⟨_,(Concrete.legal j k).2.1,(h.produce j p k).1⟩⟩,
         ⟨fun ⟨_,l,w⟩ => a.2.mp ⟨_,_,l,w⟩,
          fun ⟨j,p⟩ => ⟨_,(Concrete.legal j k).2.1,(h.produce j p k).2⟩⟩⟩

/-- When all productive rows must have one prescribed index, the
    corresponding concrete pair tests precisely that row. -/
theorem uniqueRow {j : Nat} (only : ∀ i, Productive R i → i = j) (k : Nat) :
    (Once.Produces (Unary.system M) Concrete.source (pattern j k) ↔ Productive R j) ∧
    (Once.Produces (gate M) Concrete.source (pattern j k) ↔ Productive R j) := by
  have back (a : ∃ i, Productive R i) : Productive R j := by
    obtain ⟨i,p⟩ := a
    exact (only i p) ▸ p
  have a := h.fixed k
  have count := (Concrete.legal j k).2.1
  exact ⟨⟨fun w => back (a.1.mp ⟨_,count,w⟩),fun p => (h.produce j p k).1⟩,
         ⟨fun w => back (a.2.mp ⟨_,count,w⟩),fun p => (h.produce j p k).2⟩⟩

end RowReduction

/-- A three-argument matrix is enough to test the one fixed pair. -/
theorem rowZeroTest {M : T} (q : Prim 3) (e k : Nat)
    (h : RowReduction M (holds q.rowZero e)) :
    (Once.Produces (Unary.system M) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) ∧
    (Once.Produces (gate M) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) := by
  have only (j : Nat) (p : Productive (holds q.rowZero e) j) : j = 0 := by
    obtain ⟨s,r⟩ := p 0
    exact ((Prim.rowZero_iff ..).mp r).1
  have iff0 : Productive (holds q.rowZero e) 0 ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0 := by
    unfold Productive
    simp only [Prim.rowZero_iff,true_and]
  have a := h.uniqueRow only k
  exact ⟨a.1.trans iff0,a.2.trans iff0⟩

def plan (f : Prim 4) (e : Nat) : Plan where
  cmd := D
  start := seed (evaluator f e)
  zero := num 0
  cmds := D_closed
  init := seed_closed (evaluator_closed f e)
  base := num_closed 0

def input (f : Prim 4) (e : Nat) := program (plan f e)

theorem reduction (f : Prim 4) (e : Nat) :
    RowReduction (input f e) (holds f e) :=
  assemble f e (plan f e) rfl rfl rfl

/-- These are equivalences for actual closed SKI trees. The two switches
    have the same input and each requires literal four-letter targets. -/
theorem existence (f : Prim 4) (e : Nat) (one : Bool) :
    (Admits (Unary.system (input f e)) one ↔ ∃ j, ∀ k, ∃ s, holds f e j k s) ∧
    (Admits (gate (input f e)) one ↔ ∃ j, ∀ k, ∃ s, holds f e j k s) :=
  (reduction f e).existence one

theorem everyCount (f : Prim 4) (e k : Nat) :
    (Signal.Exactly (Unary.system (input f e)) (k+1) ↔ ∃ j, Productive (holds f e) j) ∧
    (Signal.Exactly (gate (input f e)) (k+1) ↔ ∃ j, Productive (holds f e) j) :=
  (reduction f e).counts k

theorem fixedSource (f : Prim 4) (e k : Nat) :
    ((∃ q, holes q = k+1 ∧ Once.Produces (Unary.system (input f e)) Concrete.source q)
       ↔ ∃ j, Productive (holds f e) j) ∧
    ((∃ q, holes q = k+1 ∧ Once.Produces (gate (input f e)) Concrete.source q)
       ↔ ∃ j, Productive (holds f e) j) :=
  (reduction f e).fixed k

theorem testing (q : Prim 3) (e k : Nat) :
    (Once.Produces (Unary.system (input q.rowZero e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) ∧
    (Once.Produces (gate (input q.rowZero e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) :=
  rowZeroTest q e k (reduction _ _)

theorem read (f : Prim 4) (e : Nat) {x : Term 4} {q : Pattern 4} (u : 0 < holes q)
    (w : Once.Produces (Unary.system (input f e)) x q ∨
         Once.Produces (gate (input f e)) x q) :
    ∃ j, InPattern q j ∧ Productive (holds f e) j :=
  (reduction f e).recover u w

end Terminal.Matrix
