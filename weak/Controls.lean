import Lift

open WeakCL T

example (i : Nat) : (marker i).Closed false ∧ (marker i).Closed true :=
  ⟨marker_closed _ _, marker_closed _ _⟩
example : ¬ I.Closed false := by simp [T.Closed]
example : ¬ (var 0).Closed true := id
example : Step true (I ⬝ S) S := .i rfl
example (t : T) : ¬ Step false (I ⬝ S) t := by
  intro h
  cases h with
  | i e => cases e
  | left h => cases h
  | right h => cases h

example (i : Nat) : Steps false (S ⬝ marker i) (S ⬝ K) := .single (.right .k)
example (i : Nat) :
    Step false (S ⬝ K ⬝ K ⬝ marker i) (K ⬝ marker i ⬝ (K ⬝ marker i)) := .s
example (i : Nat) : Focus (RankProof.base.test i) 0 (var 0 ⬝ payload i) :=
  .inr (.here .refl)
example (i : Nat) (t : T) : ¬ Head (var 0 ⬝ payload i) t := by
  intro e
  cases e with | left h => cases h
