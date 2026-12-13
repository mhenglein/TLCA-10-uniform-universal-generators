import Lift

namespace Interval

open WeakCL T

abbrev app (a b : T) := a ⬝ b

def I : T := S ⬝ K ⬝ K
def B : T := S ⬝ (K ⬝ S) ⬝ K
def A : T := S ⬝ (K ⬝ B) ⬝ (S ⬝ I ⬝ I)
def C : T := K ⬝ K
def H : T := S ⬝ A ⬝ C
def M : T := H ⬝ H

theorem app_left {a b c : T} (p : Steps false a b) :
    Steps false (a ⬝ c) (b ⬝ c) :=
  p.left c

theorem app_right {a b c : T} (p : Steps false a b) :
    Steps false (c ⬝ a) (c ⬝ b) :=
  p.right c

theorem k_step (a b : T) : Steps false (K ⬝ a ⬝ b) a :=
  .single .k

theorem s_step (a b c : T) :
    Steps false (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) :=
  .single .s

theorem i_step (a : T) : Steps false (I ⬝ a) (a) := by
  unfold I
  exact (s_step K K a).trans (k_step a (K ⬝ a))

example (t : T) :
    Steps false (H ⬝ H ⬝ t) (A ⬝ H ⬝ (C ⬝ H) ⬝ t) := by
  unfold H
  exact (s_step A C H).left t

example (t : T) :
    Steps false (A ⬝ H ⬝ (C ⬝ H) ⬝ t)
      ((K ⬝ B) ⬝ H ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ (C ⬝ H) ⬝ t) := by
  unfold A
  exact ((s_step (K ⬝ B) (S ⬝ I ⬝ I) H).left (C ⬝ H)).left t

theorem u_step : Steps false ((S ⬝ I ⬝ I) ⬝ H) (H ⬝ H) := by
  have p₁ : Steps false ((I ⬝ H) ⬝ (I ⬝ H)) (H ⬝ (I ⬝ H)) :=
    (i_step H).left (I ⬝ H)
  have p₂ : Steps false (H ⬝ (I ⬝ H)) (H ⬝ H) :=
    (i_step H).right H
  exact (s_step I I H).trans (p₁.trans p₂)

theorem b_step (u t : T) :
    Steps false (B ⬝ u ⬝ K ⬝ t) (u ⬝ (K ⬝ t)) := by
  unfold B
  have p₁ : Steps false
      (S ⬝ (K ⬝ S) ⬝ K ⬝ u ⬝ K ⬝ t)
      ((K ⬝ S) ⬝ u ⬝ (K ⬝ u) ⬝ K ⬝ t) :=
    ((s_step (K ⬝ S) K u).left K).left t
  have p₂ : Steps false
      ((K ⬝ S) ⬝ u ⬝ (K ⬝ u) ⬝ K ⬝ t)
      (S ⬝ (K ⬝ u) ⬝ K ⬝ t) :=
    (((k_step S u).left (K ⬝ u)).left K).left t
  have p₃ : Steps false
      (S ⬝ (K ⬝ u) ⬝ K ⬝ t)
      ((K ⬝ u) ⬝ t ⬝ (K ⬝ t)) :=
    s_step (K ⬝ u) K t
  exact p₁.trans (p₂.trans (p₃.trans ((k_step u t).left (K ⬝ t))))

theorem shift (t : T) : Steps false (M ⬝ t) (M ⬝ (K ⬝ t)) := by
  have p₁ : Steps false (M ⬝ t) (A ⬝ H ⬝ (C ⬝ H) ⬝ t) := by
    unfold M
    exact (s_step A C H).left t
  have p₂ : Steps false (A ⬝ H ⬝ (C ⬝ H) ⬝ t)
      ((K ⬝ B) ⬝ H ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ (C ⬝ H) ⬝ t) := by
    unfold A
    exact ((s_step (K ⬝ B) (S ⬝ I ⬝ I) H).left (C ⬝ H)).left t
  have p₃ : Steps false
      ((K ⬝ B) ⬝ H ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ (C ⬝ H) ⬝ t)
      (B ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ (C ⬝ H) ⬝ t) := by
    exact (((k_step B H).left ((S ⬝ I ⬝ I) ⬝ H)).left (C ⬝ H)).left t
  have p₄ : Steps false
      (B ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ (C ⬝ H) ⬝ t)
      (B ⬝ ((S ⬝ I ⬝ I) ⬝ H) ⬝ K ⬝ t) := by
    exact (k_step K H).right (B ⬝ ((S ⬝ I ⬝ I) ⬝ H)) |>.left t
  have p₅ := b_step ((S ⬝ I ⬝ I) ⬝ H) t
  have p₆ := u_step
  exact p₁.trans (p₂.trans (p₃.trans (p₄.trans (p₅.trans (p₆.left (K ⬝ t))))))

theorem from_seed : ∀ i, Steps false (M ⬝ S) (M ⬝ payload i) := by
  intro i
  induction i with
  | zero => exact .refl
  | succ i ih =>
    exact ih.trans (by simpa [payload] using shift (payload i))

theorem global_family (i : Nat) :
    Steps false (K ⬝ K ⬝ (M ⬝ S)) (K ⬝ K ⬝ (M ⬝ payload i)) :=
  (from_seed i).right (K ⬝ K)

theorem global_exit (i : Nat) :
    Steps false (K ⬝ K ⬝ (M ⬝ payload i)) K :=
  .single .k

theorem global_family_exit (i : Nat) :
    Steps false (K ⬝ K ⬝ (M ⬝ S)) K :=
  (global_family i).trans (global_exit i)

theorem closed_M : (M).Closed false := by
  simp [M, H, A, C, B, I, T.Closed]

theorem payload_ne {i j : Nat} (h : i ≠ j) :
    ¬ Conv (payload i) (payload j) := by
  intro e
  exact h (payload_unique e)

theorem right_factors_ne {i j : Nat} (h : i ≠ j) :
    M ⬝ payload i ≠ M ⬝ payload j := by
  intro e
  exact h (payload_inj (T.app.inj e).2)

theorem no_finite_payload_cover :
    ¬ ∃ l : List T, ∀ i, ∃ u ∈ l, Conv (payload i) u := by
  rintro ⟨l, h⟩
  have bounded : Bdd (fun i => ∃ u ∈ l, Conv (payload i) u) :=
    Bdd.list (l := l) (p := fun u i => Conv (payload i) u) (fun u _ =>
      Bdd.unique (fun i j p q => payload_unique (p.trans q.symm)))
  obtain ⟨n, bound⟩ := bounded
  obtain ⟨u, hu, e⟩ := h n
  exact Nat.not_lt_of_ge (Nat.le_refl n) (bound n ⟨u, hu, e⟩)

theorem no_finite_right_factor_list :
    ¬ ∃ l : List T, ∀ i, M ⬝ payload i ∈ l := by
  rintro ⟨l, h⟩
  have bounded : Bdd (fun i => ∃ u ∈ l, M ⬝ payload i = u) :=
    Bdd.list (l := l) (p := fun u i => M ⬝ payload i = u) (fun u _ =>
      Bdd.unique (fun i j p q => payload_inj (T.app.inj (p.trans q.symm)).2))
  obtain ⟨n, bound⟩ := bounded
  exact Nat.not_lt_of_ge (Nat.le_refl n) (bound n ⟨M ⬝ payload n, h n, rfl⟩)

#print axioms Interval.shift
#print axioms Interval.from_seed
#print axioms Interval.global_family_exit
#print axioms Interval.no_finite_payload_cover
#print axioms Interval.no_finite_right_factor_list

end Interval
