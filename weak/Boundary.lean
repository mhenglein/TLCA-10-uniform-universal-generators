import Factors

namespace Interval

open WeakCL T

def I : T := S ⬝ K ⬝ K
def B : T := S ⬝ (K ⬝ S) ⬝ K
def A : T := S ⬝ (K ⬝ B) ⬝ (S ⬝ I ⬝ I)
def C : T := K ⬝ K
def H : T := S ⬝ A ⬝ C
def M : T := H ⬝ H

theorem k_step (a b : T) : Steps false (K ⬝ a ⬝ b) a :=
  .single .k

theorem s_step (a b c : T) :
    Steps false (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) :=
  .single .s

theorem i_step (a : T) : Steps false (I ⬝ a) (a) := by
  unfold I
  exact (s_step K K a).trans (k_step a (K ⬝ a))

theorem dup (t : T) : Steps false (S ⬝ I ⬝ I ⬝ t) (t ⬝ t) :=
  (s_step I I t).trans ((i_step t).app (i_step t))

theorem b_step (u t : T) :
    Steps false (B ⬝ u ⬝ K ⬝ t) (u ⬝ (K ⬝ t)) := by
  have f : Steps false (B ⬝ u) (S ⬝ (K ⬝ u)) := (s_step (K ⬝ S) K u).trans ((k_step S u).left (K ⬝ u))
  exact ((f.left K).left t).trans
    ((s_step (K ⬝ u) K t).trans ((k_step u t).left (K ⬝ t)))

theorem shift (t : T) : Steps false (M ⬝ t) (M ⬝ (K ⬝ t)) := by
  have f : Steps false (A ⬝ H) (B ⬝ M) :=
    (s_step (K ⬝ B) (S ⬝ I ⬝ I) H).trans ((k_step B H).app (dup H))
  have unfoldM : Steps false M (B ⬝ M ⬝ K) :=
    (s_step A C H).trans (f.app (k_step K H))
  exact (unfoldM.left t).trans (b_step M t)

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
    Steps false (K ⬝ K ⬝ (M ⬝ S)) (K ⬝ K ⬝ (M ⬝ payload i)) ∧
    Steps false (K ⬝ K ⬝ (M ⬝ payload i)) K :=
  ⟨global_family i, global_exit i⟩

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

/-- The family has pairwise joins but no single reduct common to all. -/
theorem pairwise (i j : Nat) : Conv (M ⬝ payload i) (M ⬝ payload j) :=
  (from_seed i).full.join (from_seed j).full

theorem noLocalExit : ¬ ∃ z, ∀ i, Red (M ⬝ payload i) z := by
  rintro ⟨z,h⟩
  obtain ⟨L,g⟩ := finiteFactors (M ⬝ S) .hole z
  exact no_finite_payload_cover ⟨L,fun i => (g false M (payload i) (from_seed i) (h i)).2⟩

end Interval
