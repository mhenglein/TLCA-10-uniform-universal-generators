import TerminalNormalShell
import TerminalMatrix

/-! One hole in the input program is distinct from the output pattern.
    The input hole is filled by K with e surrounding applications of S. -/
namespace Terminal.NormalInput
open WeakCL T Presentation.Choice Four
open Presentation (Term Pattern)
open Matrix (worker worker_closed evaluator RowReduction)
open Concrete (pattern)
open Prim (holds)

private def arg (f : T) (c : Ctx) : Ctx := .right (S ⬝ protect f) c
private def fn (c : Ctx) (a : T) : Ctx := .left (.right S c) (protect a)
private def fixed := d ⬝ d ⬝ D false ⬝ D true

/-- Protected syntax along the path to the one varying argument. -/
private def active (f : Prim 4) : Ctx :=
  let numeral := arg reader (.right K .hole)
  let eval := arg (worker f) numeral
  let state := fn (arg seedHead eval) (num 0)
  fn (arg fixed state) (num 0)

def context (f : Prim 4) : Ctx :=
  .left (.right S (.right (S ⬝ I) (active f))) (protect reset)

def input (f : Prim 4) (e : Nat) := (context f).plug (chain e)

private theorem delayed (f : Prim 4) (e : Nat) :
    Delays ((active f).plug (chain e)) (initial (Matrix.plan f e)) := by
  have r := Delays.const (chain_spec e).1 (chain_spec e).2
  have n := ((protect_spec reader reader_closed).app r).thenRed (decode e)
  have v := (protect_spec (worker f) (worker_closed f)).app n
  have z := protect_spec _ (num_closed 0)
  have w := ((protect_spec _ seedHead_closed).app v).app z
  have c : fixed.Closed true := ⟨⟨⟨d_closed,d_closed⟩,D_closed _⟩,D_closed _⟩
  exact ((protect_spec _ c).app w).app z

def plan (f : Prim 4) (e : Nat) : Plan :=
  { Matrix.plan f e with selector := selector (delayed f e) }

/-- The default expansion in §45 has exactly its original syntax. -/
theorem original (f : Prim 4) (e : Nat) :
    Matrix.input f e = extra (extra I (initial (Matrix.plan f e))) reset := rfl

theorem literal (f : Prim 4) (e : Nat) :
    program (plan f e) = (context f).plug (chain e) := rfl

theorem normal (f : Prim 4) (e : Nat) :
    (input f e).Closed true ∧ Normal (input f e) :=
  ⟨program_closed (plan f e),shell_normal (delayed f e)⟩

theorem choose (f : Prim 4) (e : Nat) :
    Red (input f e ⬝ K) (initial (Matrix.plan f e)) ∧
    Red (input f e ⬝ (K ⬝ I)) reset :=
  ⟨first_run (plan f e),second_run (plan f e)⟩

/-- The simulation starts from the new literal tree. In particular the
    converse covers a computation stopped inside either selection. -/
theorem reduction (f : Prim 4) (e : Nat) :
    RowReduction (input f e) (holds f e) :=
  Matrix.assemble f e (plan f e) rfl rfl rfl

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

/-- In the universal family the fixed-pair reduction uses indices at
    which every other row is ineligible. The expression f stays fixed. -/
theorem fixedPair (f : Prim 4) (e k : Nat)
    (only : ∀ j, Productive (holds f e) j → j = 0) :
    (Once.Produces (Unary.system (input f e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, holds f e 0 n s) ∧
    (Once.Produces (gate (input f e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, holds f e 0 n s) :=
  (reduction f e).uniqueRow only k

theorem testing (q : Prim 3) (e k : Nat) :
    (Once.Produces (Unary.system (input q.rowZero e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) ∧
    (Once.Produces (gate (input q.rowZero e)) Concrete.source (pattern 0 k)
       ↔ ∀ n, ∃ s, q.run (Prim.args3 e n s) = 0) :=
  Matrix.rowZeroTest q e k (reduction _ _)

theorem read (f : Prim 4) (e : Nat) {x : Term 4} {q : Pattern 4} (u : 0 < holes q)
    (w : Once.Produces (Unary.system (input f e)) x q ∨
         Once.Produces (gate (input f e)) x q) :
    ∃ j, InPattern q j ∧ Productive (holds f e) j :=
  (reduction f e).recover u w

end Terminal.NormalInput
