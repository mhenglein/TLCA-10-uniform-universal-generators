import MaskShift

/-! Count only the positions after the cut when shifting to a later
good length. Repeated shifts must not pay again for the same prefix. -/
namespace Reading
open WeakCL T
open scoped Classical

/-- The positions a+1 through a+s with predicate f. -/
noncomputable def tally (f : Nat → Prop) (a : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => tally f a s + if f (a+s+1) then 1 else 0

noncomputable def count (p : T) (n : Nat) := tally (E p n) 0 n

variable {p x y : T} {f g : Nat → Prop} {a b i j n r s d k : Nat}

theorem tally_le (f : Nat → Prop) (a s : Nat) : tally f a s ≤ s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih => rw [tally]; split <;> omega

theorem tally_mono (h : ∀ i, 0 < i → i ≤ s → f (a+i) → g (b+i)) :
    tally f a s ≤ tally g b s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    have e := ih (fun i l r => h i l (by omega))
    have t := h (s+1) (by omega) (by omega)
    rw [tally,tally]
    split <;> split <;> first | omega | exact absurd (t (by assumption)) (by assumption)

theorem tally_add (f : Nat → Prop) (a d s : Nat) :
    tally f a (d+s) = tally f a d + tally f (a+d) s := by
  induction s with
  | zero => simp [tally]
  | succ s ih =>
    rw [Nat.add_succ,tally,ih]
    conv => rhs; rhs; rw [tally]
    simp only [Nat.add_assoc]

theorem count_step (p : T) (n : Nat) : count p (n+1) ≤ count p n + 1 := by
  have h : tally (E p (n+1)) 0 n ≤ tally (E p n) 0 n :=
    tally_mono (fun i l r q => q.earlier (by omega) (by omega))
  unfold count
  rw [tally]
  split <;> omega

theorem count_grow (p : T) (l : n ≤ r) : count p r ≤ count p n + (r-n) := by
  induction l with
  | refl => omega
  | @step j hj ih =>
    change count p (j+1) ≤ count p n + ((j+1)-n)
    have jl : n ≤ j := hj
    have := count_step p j
    omega

/-- Shift the tail, not the total. Positions at or before a are charged
only once, when returning to the complete count. -/
theorem tail_step (l : Conv (word p a) x) (r : Conv (word p (a+d)) y)
    (m : Display a (a+d) x y) (s : Nat) :
    tally (E p (a+s)) a s ≤ tally (E p (a+(d+s))) a (d+s) := by
  rw [tally_add _ a d s, ← Nat.add_assoc a d s]
  exact Nat.le_add_left_of_le (tally_mono (fun _ h e => (shift l r m h e).mp))

theorem tail_good (l : Conv (word p a) x) (r : Conv (word p (a+d)) y)
    (m : Display a (a+d) x y) (pos : 0 < d) (s : Nat)
    (good : a+s ≤ n) :
    tally (E p (a+s)) a s ≤ count p n + (d-1) := by
  suffices ∀ t u, n = a+u+t → tally (E p (a+u)) a u ≤ count p n + (d-1) from
    this (n-(a+s)) s (by omega)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u e
    have step := tail_step l r m u
    by_cases h : d ≤ t
    · exact Nat.le_trans step (ih (t-d) (by omega) (d+u) (by omega))
    by_cases same : t = 0
    · have q : count p n = tally (E p n) 0 a + tally (E p n) a u := by
        rw [show n = a+u by omega]
        unfold count
        rw [tally_add _ 0 a u,Nat.zero_add]
      rw [show a+u = n by omega]
      omega
    have q := count_grow p (show n ≤ a+(d+u) by omega)
    unfold count at q
    rw [tally_add _ 0 a (d+u),Nat.zero_add] at q
    unfold count
    omega

/-- Lemma 32.3 after the construction of the two displays. There
is no bound on gaps between the lengths with small counts. -/
theorem bounded (l : Conv (word p a) x) (r : Conv (word p (a+d)) y)
    (m : Display a (a+d) x y) (pos : 0 < d)
    (often : ∀ s, ∃ n, s ≤ n ∧ count p n ≤ k) (s : Nat) :
    count p s ≤ a + k + (d-1) := by
  by_cases h : s ≤ a
  · exact Nat.le_trans (tally_le (E p s) 0 s) (by omega)
  obtain ⟨n,le,g⟩ := often s
  have q := tail_good l r m pos (s-a) (show a+(s-a) ≤ n by omega)
  have w : a+(s-a) = s := by omega
  rw [w] at q
  have t : count p s = tally (E p s) 0 a + tally (E p s) a (s-a) := by
    have v := tally_add (E p s) 0 a (s-a)
    rw [w,Nat.zero_add] at v
    exact v
  have := tally_le (E p s) 0 a
  omega

end Reading
