import TerminalResult

/-! The same reduction separates the quantifiers. A successful row
    determines the pattern. Prescribing its index leaves a second-level
    problem, even when all choices except the closed input are fixed. -/
namespace Terminal
open WeakCL T Presentation.Choice Four
open Output (Code Realizes)
open Presentation (Term Pattern)

def fixedSource (J : Code) : Term 4 := put (source push (decoder J))

/-- No occurrence of the value computer A in this definition. -/
def fixedPattern (J : Code) (j k : Nat) : Pattern 4 :=
  .app (.fixed (put (K ⬝ (startRun push (decoder J) ⬝ reset))))
    (.app (.fixed (put (d ⬝ d ⬝ D false ⬝ D true ⬝ (loop ⬝ payload j)))) (Once.copies k))

theorem legal (J : Code) (j k : Nat) :
    (fixedSource J).Closed ∧ holes (fixedPattern J j k) = k+1 ∧
    (∃ a b, fixedPattern J j k = .app a b) ∧
    ∀ t : Term 4, t.Closed → ((fixedPattern J j k).fill t).Closed := by
  have count := Once.count (n := 4) k .hole
  change holes (Once.copies k) = (k+1) * 1 at count
  rw [Nat.mul_one] at count
  refine ⟨put_closed _,?_,⟨_,_,rfl⟩,?_⟩
  · simp only [fixedPattern,holes,Nat.zero_add,count]
  intro t c
  have eq := Once.fill k .hole t
  change ((Once.copies k).fill t) = Once.bundle k (fun _ => t) at eq
  have h : ((Once.copies k).fill t).Closed := eq.symm ▸ Once.bundled k _ (fun _ => c)
  exact ⟨put_closed _,put_closed _,h⟩

variable {A J : Code} {c : Codes} {R : Nat → Nat → Nat → Prop}
  [∀ j k s, Decidable (R j k s)]

theorem produce {j : Nat} (a : Realizes A (value c R)) (r : Realizes J c.col)
    (h : Productive R j) (k : Nat) :
    Once.Produces (Unary.system (inputTerm A)) (fixedSource J) (fixedPattern J j k) ∧
    Once.Produces (gate (inputTerm A)) (fixedSource J) (fixedPattern J j k) := by
  have both (t : Term 4) (ct : t.Closed) :=
    (positive a r h).2.2.2 (Once.bundle k (fun _ => t)) (Once.bundled k _ (fun _ => ct))
  constructor <;> intro t ct <;>
    have q := both t ct <;>
    rw [← Once.fill] at q
  · exact q.2.1
  · exact q.2.2

/-- When the pattern may be chosen, even the source may be fixed. -/
theorem sameSource (a : Realizes A (value c R)) (r : Realizes J c.col) (k : Nat) :
    ((∃ q, holes q = k+1 ∧ Once.Produces (Unary.system (inputTerm A)) (fixedSource J) q)
       ↔ ∃ j, Productive R j) ∧
    ((∃ q, holes q = k+1 ∧ Once.Produces (gate (inputTerm A)) (fixedSource J) q)
       ↔ ∃ j, Productive R j) := by
  have e := everyCount a r k
  exact ⟨⟨fun ⟨_,g,w⟩ => e.1.mp ⟨_,_,g,w⟩,
            fun ⟨j,h⟩ => ⟨_,(legal J j k).2.1,(produce a r h k).1⟩⟩,
         ⟨fun ⟨_,g,w⟩ => e.2.mp ⟨_,_,g,w⟩,
            fun ⟨j,h⟩ => ⟨_,(legal J j k).2.1,(produce a r h k).2⟩⟩⟩

/-- When only row zero can be productive, the complete pair is fixed. -/
theorem testing {Q : Nat → Nat → Prop} [∀ k s, Decidable (Q k s)]
    (a : Realizes A (value c (fun j k s => j = 0 ∧ Q k s))) (r : Realizes J c.col) (k : Nat) :
    (Once.Produces (Unary.system (inputTerm A)) (fixedSource J) (fixedPattern J 0 k)
       ↔ ∀ n, ∃ s, Q n s) ∧
    (Once.Produces (gate (inputTerm A)) (fixedSource J) (fixedPattern J 0 k)
       ↔ ∀ n, ∃ s, Q n s) := by
  let R' := fun (j : Nat) k s => j = 0 ∧ Q k s
  have good (h : ∀ n, ∃ s, Q n s) : Productive R' 0 := by
    intro n
    obtain ⟨s,q⟩ := h n
    exact ⟨s,rfl,q⟩
  have back (h : ∃ j, Productive R' j) : ∀ n, ∃ s, Q n s := by
    obtain ⟨j,g⟩ := h
    intro n
    obtain ⟨s,_,q⟩ := g n
    exact ⟨s,q⟩
  have e := sameSource a r k
  have count := (legal J 0 k).2.1
  exact ⟨⟨fun h => back (e.1.mp ⟨_,count,h⟩),fun h => (produce a r (good h) k).1⟩,
         ⟨fun h => back (e.2.mp ⟨_,count,h⟩),fun h => (produce a r (good h) k).2⟩⟩

end Terminal
