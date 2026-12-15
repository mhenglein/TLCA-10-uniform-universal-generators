import TerminalColumn
import TerminalCandidate

/-! Specialize the two-switch reduction to the literal pairing of §42.
    The only machine hypothesis left is evaluation of the instance. -/
namespace Terminal.Concrete
open Presentation Presentation.Choice Four
open Output (Code Realizes)
open Coding (codes)
open Column (column column_run)

/-- Neither definition mentions a predicate or a value computer. -/
def source : Term 4 := fixedSource column
def pattern (j k : Nat) : Pattern 4 := fixedPattern column j k

theorem legal (j k : Nat) :
    source.Closed ∧ holes (pattern j k) = k+1 ∧
    (∃ l r, pattern j k = .app l r) ∧
    ∀ t : Term 4, t.Closed → ((pattern j k).fill t).Closed :=
  Terminal.legal column j k

variable {A : Code} {R : Nat → Nat → Nat → Prop} [∀ j k s, Decidable (R j k s)]

theorem existence (a : Realizes A (value codes R)) (one : Bool) :
    (Admits (Unary.system (inputTerm A)) one ↔ ∃ j, Productive R j) ∧
    (Admits (gate (inputTerm A)) one ↔ ∃ j, Productive R j) :=
  equivalences a column_run one

theorem counts (a : Realizes A (value codes R)) (k : Nat) :
    (Signal.Exactly (Unary.system (inputTerm A)) (k+1) ↔ ∃ j, Productive R j) ∧
    (Signal.Exactly (gate (inputTerm A)) (k+1) ↔ ∃ j, Productive R j) :=
  everyCount a column_run k

theorem fixed (a : Realizes A (value codes R)) (k : Nat) :
    ((∃ q, holes q = k+1 ∧ Once.Produces (Unary.system (inputTerm A)) source q)
       ↔ ∃ j, Productive R j) ∧
    ((∃ q, holes q = k+1 ∧ Once.Produces (gate (inputTerm A)) source q)
       ↔ ∃ j, Productive R j) :=
  sameSource a column_run k

theorem test {Q : Nat → Nat → Prop} [∀ k s, Decidable (Q k s)]
    (a : Realizes A (value codes (fun j k s => j = 0 ∧ Q k s))) (k : Nat) :
    (Once.Produces (Unary.system (inputTerm A)) source (pattern 0 k)
       ↔ ∀ n, ∃ s, Q n s) ∧
    (Once.Produces (gate (inputTerm A)) source (pattern 0 k)
       ↔ ∀ n, ∃ s, Q n s) :=
  testing a column_run k

end Terminal.Concrete
