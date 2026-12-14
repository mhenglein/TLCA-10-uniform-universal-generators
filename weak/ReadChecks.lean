import ReadCut

/-! Positive and negative controls for the cut lemma. -/
namespace Reading.Checks
open WeakCL T

def word := T.var 0 ⬝ T.var 1

theorem both : Reads 0 word ∧ Reads 1 word :=
  ⟨.hit rfl,.select ⟨0,rfl⟩ .last (.hit rfl)⟩

/-- Selection after appending a clear input exposes the hidden operand. -/
theorem afterSupply : Reads 0 (S ⬝ I ⬝ (K ⬝ .var 0)) := by
  apply Reads.supply (j := 1) (by decide)
  exact .path (y := .var 1 ⬝ .var 0) (.cons .s (Steps.app (.single (.i rfl)) (.single .k)))
    (.select ⟨1,rfl⟩ .last (.hit rfl))

/-- The later input is copied across the cut by S. -/
theorem copied (u : T) (e : Red (S ⬝ .var 0 ⬝ I) u) : Visible 0 u := by
  have p : Inspect 0 1 ((S ⬝ .var 0 ⬝ I) ⬝ .var 1)
      (word ⬝ (I ⬝ .var 1)) := .path .start (.single .s)
  exact cut (tail := [.var 1]) (by exact ⟨⟨trivial,by simp [Avoid]⟩,trivial⟩)
    (by simp [Avoid]) p (.hit rfl) (.select ⟨0,rfl⟩ (.prev .last) (.hit rfl)) e

/-- A paid selection can recover the first input alone. -/
theorem alone : Inspect 0 1 ((K ⬝ I ⬝ .var 0) ⬝ .var 1) (.var 0) ∧
    Reads 0 (.var 0) := ⟨.right (.left .start),.hit rfl⟩

theorem noPair {t : T} (p : Inspect 0 1 ((K ⬝ I ⬝ .var 0) ⬝ .var 1) t)
    (l : Reads 0 t) (r : Reads 1 t) : False :=
  covered_iff.mp Covered.id
    (cut (tail := [.var 1]) (by exact ⟨⟨trivial,trivial⟩,by simp [Avoid]⟩)
      (by simp [Avoid]) p l r (.single .k))

/-- The later name must be absent in the prefix. -/
theorem early : Red (K ⬝ I ⬝ word) I ∧ ¬ Visible 0 I ∧
    Inspect 0 1 (K ⬝ I ⬝ word) word ∧ Reads 0 word ∧ Reads 1 word :=
  ⟨.single .k,covered_iff.mp .id,.right .start,both⟩

/-- An extension that supplies the first name anew also invalidates the conclusion. -/
theorem resupply : Avoid 1 I ∧ ¬ Visible 0 I ∧
    Inspect 0 1 ([T.var 0,T.var 1].foldl T.app I) word ∧ Reads 0 word ∧ Reads 1 word :=
  ⟨trivial,covered_iff.mp .id,.path .start (.single (.left (.i rfl))),both⟩

end Reading.Checks
