import Std

/- Delete entries at or below a threshold. Words are indexed by natural numbers,
   with unused positions set to zero. Maps only matter on the indicated support. -/
namespace Trace

abbrev Word := Nat → Nat

structure Match (a : Nat) (x y : Word) (f : Nat → Nat) : Prop where
  eq : ∀ i, a < x i → y (f i) = x i
  order : ∀ i j, a < x i → a < x j → i < j → f i < f j
  onto : ∀ j, a < y j → ∃ i, a < x i ∧ f i = j

variable {a b : Nat} {x y z : Word} {f g : Nat → Nat}

theorem Match.up (p : Match a x y f) (le : a ≤ b) : Match b x y f where
  eq i h := p.eq i (Nat.lt_of_le_of_lt le h)
  order i j h k := p.order i j (Nat.lt_of_le_of_lt le h) (Nat.lt_of_le_of_lt le k)
  onto j h := by
    obtain ⟨i, hi, rfl⟩ := p.onto j (Nat.lt_of_le_of_lt le h)
    exact ⟨i, (p.eq i hi) ▸ h, rfl⟩

theorem Match.comp (p : Match a x y f) (q : Match a y z g) :
    Match a x z (fun i => g (f i)) where
  eq i h := (q.eq _ (by rw [p.eq i h]; exact h)).trans (p.eq _ h)
  order i j h k l := q.order _ _ (by rw [p.eq i h]; exact h)
    (by rw [p.eq j k]; exact k) (p.order i j h k l)
  onto j h := by
    obtain ⟨u, hu, rfl⟩ := q.onto j h
    obtain ⟨i, hi, rfl⟩ := p.onto u hu
    exact ⟨i, hi, rfl⟩

theorem Match.reverse (p : Match a x y f) : ∃ g, Match a y x g := by
  have sel : ∀ j, ∃ i, a < y j → a < x i ∧ f i = j := by
    intro j
    by_cases h : a < y j
    · obtain ⟨i, e⟩ := p.onto j h
      exact ⟨i, fun _ => e⟩
    · exact ⟨0, fun t => (h t).elim⟩
  let g j := Classical.choose (sel j)
  have inv (j) (h : a < y j) : a < x (g j) ∧ f (g j) = j :=
    Classical.choose_spec (sel j) h
  have mono (i j) (h : a < x i) (k : a < x j) (u : f i ≤ f j) : i ≤ j :=
    Nat.le_of_not_gt fun l => Nat.not_lt_of_ge u (p.order j i k h l)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j h
    obtain ⟨e, t⟩ := inv j h
    exact (p.eq _ e).symm.trans (congrArg y t)
  · intro i j h k l
    obtain ⟨e, t⟩ := inv i h
    obtain ⟨d, s⟩ := inv j k
    have lt : f (g i) < f (g j) := by rwa [t,s]
    have le := mono _ _ e d (Nat.le_of_lt lt)
    exact Nat.lt_of_le_of_ne le (fun eq => Nat.ne_of_lt lt (congrArg f eq))
  · intro i h
    have u : a < y (f i) := by rwa [p.eq i h]
    obtain ⟨e, t⟩ := inv _ u
    exact ⟨f i, u, Nat.le_antisymm (mono _ _ e h (Nat.le_of_eq t)) (mono _ _ h e (Nat.le_of_eq t.symm))⟩

-- An increasing self-map of a subset of the naturals cannot move a point
-- to the left. Look at the image of a hypothetical counterexample.
theorem forward (keeps : ∀ i, a < x i → a < x (f i))
    (ord : ∀ i j, a < x i → a < x j → i < j → f i < f j)
    (i : Nat) (hi : a < x i) : i ≤ f i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Nat.le_of_not_gt
    intro l
    exact Nat.not_lt_of_ge (ih _ l (keeps i hi)) (ord _ _ (keeps i hi) hi l)

theorem Match.fixed (p : Match a x x f) (i : Nat) (h : a < x i) : f i = i := by
  have le := forward (fun j t => by rwa [p.eq j t]) p.order
  apply Nat.le_antisymm _ (le i h)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j, hj, e⟩ := p.onto i h
    have l := le j hj
    rw [e] at l
    rcases Nat.eq_or_lt_of_le l with rfl | lt
    · exact Nat.le_of_eq e
    · have z := ih j lt hj
      omega

theorem prefixBound (x : Word) (n : Nat) : ∃ b, ∀ i, i ≤ n → x i ≤ b := by
  induction n with
  | zero => exact ⟨x 0, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨b, t⟩ := ih
    refine ⟨max b (x (n+1)), fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (t i (by omega)) (Nat.le_max_left ..)

/-- An increasing map preserving the high part, bijective on a still
    higher part, fixes every high position if the values are unbounded. -/
theorem rigid (hi : ∀ i, a < x i → a < x (f i))
    (ord : ∀ i j, a < x i → a < x j → i < j → f i < f j)
    (top : Match b x x f) (unb : ∀ k, ∃ i, k < x i)
    (n : Nat) (hn : a < x n) : f n = n := by
  obtain ⟨u, p⟩ := prefixBound x n
  obtain ⟨m, hm⟩ := unb (max a (max b u))
  have mfix := top.fixed m (by omega)
  have nm : n < m := by
    apply Classical.byContradiction; intro h
    have := p m (by omega)
    omega
  have mh : a < x m := by omega
  have lower := forward hi ord
  suffices ∀ d i, a < x i → i < m → m - i = d → f i = i from this _ n hn nm rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i h l e
    rcases Nat.eq_or_lt_of_le (lower i h) with t | t
    · exact t.symm
    · have lt := ord i m h mh l
      have t' := ord i (f i) h (hi i h) t
      have fixed := ih (m - f i) (by omega) (f i) (hi i h) (by omega) rfl
      omega

/-- y is the target trace, f sends its positive positions back into x. -/
structure Pull (x y : Word) (f : Nat → Nat) : Prop where
  le : ∀ i, y i ≤ x (f i)
  order : ∀ i j, 0 < y i → 0 < y j → i < j → f i < f j
  high : ∃ b, Match b y x f

theorem Pull.comp (p : Pull x y f) (q : Pull y z g) :
    Pull x z (fun i => f (g i)) := by
  obtain ⟨c, s⟩ := p.high
  obtain ⟨d, t⟩ := q.high
  refine ⟨fun i => Nat.le_trans (q.le i) (p.le _), ?_, max c d,
    (t.up (Nat.le_max_right ..)).comp (s.up (Nat.le_max_left ..))⟩
  exact fun i j u v l => p.order _ _ (Nat.lt_of_lt_of_le u (q.le i))
    (Nat.lt_of_lt_of_le v (q.le j)) (q.order i j u v l)

/-- The reference path gives one fixed cutoff a. The actual path can
    have arbitrarily large cutoffs. Only its first intermediate label is bounded. -/
theorem firstBound (x : Word) (a : Nat) :
    ∃ B, ∀ (y z : Word) (r p q : Nat → Nat), Match a x z r →
      Pull x y p → Pull y z q → ∀ j, (∀ i, i < j → y i = 0) → y j ≤ B := by
  by_cases h : ∀ k, ∃ i, k < x i
  · obtain ⟨n, hn⟩ := h a
    obtain ⟨B, pref⟩ := prefixBound x n
    refine ⟨B, ?_⟩
    intro y z r p q ref left right j first
    by_cases hy : 0 < y j
    · have whole := left.comp right
      obtain ⟨b, top⟩ := whole.high
      have val (i) (e : a < x i) : a < z (r i) := by rwa [ref.eq i e]
      have pos (i) (e : a < x i) : 0 < z (r i) := Nat.lt_of_le_of_lt (Nat.zero_le _) (val i e)
      have fix : p (q (r n)) = n :=
        rigid (fun i e => Nat.lt_of_lt_of_le (val i e) (whole.le _))
          (fun i j u v l => whole.order _ _ (pos i u) (pos j v) (ref.order i j u v l))
          ((ref.up (Nat.le_max_left a b)).comp (top.up (Nat.le_max_right ..))) h n hn
      have hp : p j ≤ n := by
        have u := right.le (r n)
        have v := pos n hn
        have jl : j ≤ q (r n) := Nat.le_of_not_gt fun lt => by
          have := first _ lt
          omega
        rcases Nat.eq_or_lt_of_le jl with e | e
        · rw [← e] at fix
          exact Nat.le_of_eq fix
        · have := left.order _ _ hy (by omega) e
          omega
      exact Nat.le_trans (left.le j) (pref _ hp)
    · omega
  · have bound : ∃ B, ∀ i, x i ≤ B := by
      apply Classical.byContradiction
      intro no
      apply h
      intro k
      apply Classical.byContradiction
      intro bad
      exact no ⟨k, fun i => Nat.le_of_not_gt fun e => bad ⟨i, e⟩⟩
    obtain ⟨B, h⟩ := bound
    exact ⟨B, fun _ _ _ _ _ _ p _ j _ => Nat.le_trans (p.le j) (h _)⟩

/-- Compare every actual detour ending in the cheap cone of one fixed u.
    Each arrow X → Y admits some projection, with no preassigned cutoff. -/
def Path (x y : Word) := ∃ f, Pull x y f
def Cone (b : Nat) (u z : Word) := ∃ f, Match b z u f

theorem detour (x u : Word) (b : Nat) :
    ∃ B, ∀ y z, Path x y → Path y z → Cone b u z →
      ∀ j, (∀ i, i < j → y i = 0) → y j ≤ B := by
  by_cases hex : ∃ w, Path x w ∧ Cone b u w
  · obtain ⟨w, ⟨_, p⟩, ⟨_, q⟩⟩ := hex
    obtain ⟨a, h⟩ := p.high
    obtain ⟨_, inv⟩ := h.reverse
    have base := (inv.up (Nat.le_max_left a b)).comp (q.up (Nat.le_max_right ..))
    obtain ⟨B, H⟩ := firstBound x (max a b)
    refine ⟨B, ?_⟩
    rintro y z ⟨_, left⟩ ⟨_, right⟩ ⟨_, m⟩
    obtain ⟨_, r⟩ := m.reverse
    exact H y z _ _ _ (base.comp (r.up (Nat.le_max_right ..))) left right
  · refine ⟨0, ?_⟩
    rintro y z ⟨_, left⟩ ⟨_, right⟩ m
    exact (hex ⟨z, ⟨_, left.comp right⟩, m⟩).elim

-- A bounded word admits a shift. An unbounded word above every cutoff
-- cannot lose its first term through that same shift.
example : Pull (fun _ => 1) (fun _ => 1) Nat.succ := by
  refine ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => Nat.succ_lt_succ, 1, ?_, ?_, ?_⟩
  all_goals intro i; simp

example : ¬ Pull (fun i => i + 1) (fun i => i + 1) Nat.succ := by
  rintro ⟨_, _, b, h⟩
  have e := h.eq b (Nat.lt_succ_self _)
  omega

example {w : Word} (h : Pull w (fun _ => 0) f) : ∃ B, ∀ i, w i ≤ B := by
  obtain ⟨B, m⟩ := h.high
  refine ⟨B, fun i => Nat.le_of_not_gt fun high => ?_⟩
  obtain ⟨_, bad, _⟩ := m.onto i high
  exact Nat.not_lt_zero _ bad

#print axioms Trace.firstBound
#print axioms Trace.detour
end Trace
