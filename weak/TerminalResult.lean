import TerminalSimulation
import TerminalDescent
import TerminalRows
import TerminalMachine
import PlugOnce

/-! Equivalences for the literal gate families. The input machine A outputs
    the value in TerminalRows. A second machine J reads the column and is
    used in the witness pair and absent from M. Neither machine is a switch oracle. -/
namespace Terminal
open WeakCL T Presentation.Choice Four
open Output (Code Realizes)
open Presentation (Term)

def plan (A : Code) : Plan where
  cmd := D
  start := seed (evaluator A)
  zero := num 0
  cmds := D_closed
  init := seed_closed (evaluator_closed A)
  base := num_closed 0

/-- Only the value computer occurs in the input M. -/
def inputTerm (A : Code) := program (plan A)

theorem closed (A : Code) : (inputTerm A).Closed true := program_closed _

theorem word_eq (A : Code) (s : List Bool) :
    stateWord (plan A) s = track D (seed (evaluator A)) s := by
  induction s with
  | nil => rfl
  | cons b _ ih => exact congrArg (D b ⬝ ·) ih

private theorem stack_eq (A : Code) (n : Nat) : iterate push (plan A).zero n = num n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (push ⬝ ·) ih).trans (next_num n)

variable {A J : Code} {g : Nat → Nat}

theorem sparse (a : Realizes A g) (f : FiniteFibres g) : Rare (plan A) := by
  intro t
  obtain ⟨N,h⟩ := rare (evaluator_run a) f t
  exact ⟨N,fun s => by rw [word_eq]; exact h s⟩

/-- The obstruction uses no reader and no assumption about positive
    instances. The context and the actual source may have free names. -/
theorem bounded (a : Realizes A g) (f : FiniteFibres g) (x : T) (C : Ctx) :
    Bdd (fun n => Walk (plan A) x (C.plug (marker n))) :=
  finite_markers (simulation _) (sparse a f) x C

theorem negative (a : Realizes A g) (f : FiniteFibres g) (one : Bool) :
    (¬ Admits (Unary.system (inputTerm A)) one) ∧ (¬ Admits (gate (inputTerm A)) one) :=
  excludes (simulation _) (sparse a f) one

/-- It suffices that the reader cover every index on one fibre. -/
theorem success_on {col : Nat → Nat} {j : Nat} (a : Realizes A g) (r : Realizes J col)
    (hits : ∀ k, ∃ n, g n = j ∧ col n = k) :
    Success (plan A) push (decoder J) (loop ⬝ payload j) := by
  intro t d
  obtain ⟨k,w⟩ := decoder_run r t d
  obtain ⟨n,e,z⟩ := hits k
  refine ⟨n,?_,?_⟩
  · rw [word_eq,← e]
    exact terminal (evaluator_run a) n
  · rw [stack_eq]
    exact w n z

variable {c : Codes} {R : Nat → Nat → Nat → Prop} [∀ j k s, Decidable (R j k s)]

theorem successful {j : Nat} (a : Realizes A (value c R)) (r : Realizes J c.col)
    (h : Productive R j) : Success (plan A) push (decoder J) (loop ⬝ payload j) :=
  success_on a r (row_code h)

/-- The witness source is fixed by the column reader alone. The pattern
    also uses the successful row. Both precede the arbitrary target. -/
theorem positive {j : Nat} (a : Realizes A (value c R)) (r : Realizes J c.col)
    (h : Productive R j) :
    let X : Term 4 := put (source push (decoder J))
    let C := display (plan A) push (decoder J) (loop ⬝ payload j)
    X.Closed ∧ holes C = 1 ∧ (∃ l r, C = .app l r) ∧
      ∀ t, t.Closed → (C.fill t).Closed ∧
        Path (Unary.system (inputTerm A)) X (C.fill t) ∧
        Path (gate (inputTerm A)) X (C.fill t) :=
  witnesses (successful a r h)

/-- Both existence predicates, for a single hole or for some positive
    number of identical holes. No candidate is assumed on the left. -/
theorem equivalences (a : Realizes A (value c R)) (r : Realizes J c.col) (one : Bool) :
    (Admits (Unary.system (inputTerm A)) one ↔ ∃ j, Productive R j) ∧
    (Admits (gate (inputTerm A)) one ↔ ∃ j, Productive R j) := by
  by_cases h : ∃ j, Productive R j
  · obtain ⟨j,g⟩ := h
    have u := generates (successful a r g) one
    exact ⟨iff_of_true u.1 ⟨j,g⟩,iff_of_true u.2 ⟨j,g⟩⟩
  · have u := negative a (finite_fibres h) one
    exact ⟨iff_of_false u.1 h,iff_of_false u.2 h⟩

/-- The same M for every prescribed positive multiplicity, including one. -/
theorem everyCount (a : Realizes A (value c R)) (r : Realizes J c.col) (k : Nat) :
    (Signal.Exactly (Unary.system (inputTerm A)) (k+1) ↔ ∃ j, Productive R j) ∧
    (Signal.Exactly (gate (inputTerm A)) (k+1) ↔ ∃ j, Productive R j) := by
  have u := equivalences a r true
  exact ⟨(Once.unaryCounts _ k).2.trans u.1,(Once.gateCounts _ k).2.trans u.2⟩

end Terminal
