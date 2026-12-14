import MaskCount
import Register

/-! Controls for the shift and the quantitative bound. -/
namespace Reading
open WeakCL T
open Presentation.Choice.Register

theorem Display.closed {x : T} (c : x.Closed true) (a b : Nat) :
    Display a b x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .id
  | var => exact False.elim c
  | app _ _ l r => exact .app (l c.1) (r c.2)

namespace MaskChecks

/-- Same blank, one extra hidden argument. Later positions translate. -/
theorem extra {i n : Nat} (p : 0 < i) (h : i ≤ n) :
    E I (1+n) (1+i) ↔ E I (2+n) (2+i) := by
  have one : Red (word I 1) (.var 1) := .single (.i rfl)
  have two : Red (word I 2) (.var 1 ⬝ .var 2) := one.left _
  have d : Display 1 2 (.var 1) (.var 1 ⬝ .var 2) := by
    refine .blank ⟨_,rfl⟩ (fun j l => Nat.ne_of_lt l) ⟨_,rfl⟩ ?_
    intro j l
    exact ⟨Nat.ne_of_lt (by omega : 1 < j),Nat.ne_of_lt l⟩
  exact shift one.conv two.conv d p h

theorem survives (n : Nat) : E I (2+(n+1)) (2+(n+1)) :=
  (extra (Nat.zero_lt_succ n) (Nat.le_refl _)).mp
    (Indexed.identityAll (by omega) (Nat.le_refl _))

/-- Erasing a box containing the target would invalidate the result. -/
theorem internal :
    Call (.var 0 ⬝ .var 1) ∧ Call (.var 0) ∧
    ¬ Hidden 1 (.var 0 ⬝ .var 1) ∧ Hidden 1 (.var 0) ∧
    ¬ Mask 1 1 (.var 0 ⬝ .var 1) (.var 0) := by
  have h : Reads 1 (.var 0 ⬝ .var 1) := .select ⟨_,rfl⟩ .last (.hit rfl)
  have g : Hidden 1 (.var 0) := ⟨_,.refl,.ofAvoid (by decide : 0 ≠ 1)⟩
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,fun e => e.unread h,g,fun m => g.unread (m.reads h)⟩

/-- A displayed prefix need not itself be reachable. The new theorem
also allows a pure expansion by I on the display side. -/
theorem expanded {i n : Nat} (p : 0 < i) (h : i ≤ n) :
    E K n i ↔ E (I ⬝ K) n i := by
  have d : Display 0 0 (I ⬝ K) (I ⬝ K) := .app .id .k
  have c : Conv (word K 0) (I ⬝ K) :=
    ⟨_,.refl,.single (.i rfl)⟩
  have r : Conv (word (I ⬝ K) 0) (I ⬝ K) := .refl _
  simpa only [Nat.zero_add] using (shift c r d p h)

theorem resetWord (n : Nat) : Red (word B n) B := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (ih.left _).trans (reset _)

theorem empty (n : Nat) : count B n = 0 := by
  have zero (k : Nat) : tally (E B n) 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have z : ¬ E B n (0+k+1) := by
        intro e
        have a := word_avoid branches.2 (Nat.zero_lt_succ (0+k))
        exact covered_iff.mp (.ofAvoid a) (g_iff.mp (e B (resetWord n))).2.2
      rw [tally,ih,ite_eq_right z]
  exact zero n

/-- A concrete nonempty family with a closed program and literal returns.
For the hypothesis supply only the square lengths. -/
theorem squares (n : Nat) : count B n ≤ 0 := by
  have hits (s : Nat) : ∃ i, s ≤ i ∧ count B i ≤ 0 :=
    ⟨(s+1)*(s+1),Nat.le_trans (Nat.le_succ _)
        (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)),by rw [empty]; exact Nat.le_refl _⟩
  exact bounded (resetWord 0).conv (resetWord (0+1)).conv (.closed branches.2 _ _)
    (by decide) hits n

end MaskChecks
end Reading
