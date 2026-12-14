import Rigidity

/-! Reversing a cheap contraction can insert low events. Only the
positions above the fixed budget have to pull back in order. -/
namespace Directed
open Trace

structure Link (p : Nat) (x y : Word) (f : Nat → Nat) : Prop where
  le : ∀ i, p < y i → y i ≤ x (f i)
  order : ∀ i j, p < y i → p < y j → i < j → f i < f j
  high : ∃ b, Match b y x f

variable {p a : Nat} {x y z : Word} {f g r : Nat → Nat}

theorem Link.refl (p : Nat) (x : Word) : Link p x x id :=
  ⟨fun _ _ => Nat.le_refl _, fun _ _ _ _ e => e,
    0, fun _ _ => rfl, fun _ _ _ _ e => e, fun i h => ⟨i,h,rfl⟩⟩

theorem Link.comp (l : Link p x y f) (m : Link p y z g) :
    Link p x z (fun i => f (g i)) := by
  obtain ⟨b,h⟩ := l.high
  obtain ⟨c,k⟩ := m.high
  have mid (i) (e : p < z i) := Nat.lt_of_lt_of_le e (m.le i e)
  exact ⟨fun i e => Nat.le_trans (m.le i e) (l.le _ (mid i e)),
    fun i j u v t => l.order _ _ (mid i u) (mid j v) (m.order _ _ u v t),
    max b c, (k.up (Nat.le_max_right ..)).comp (h.up (Nat.le_max_left ..))⟩

/-- The reference gives a single cutoff a. No upper bound on the
threshold for the actual comparison is needed. -/
theorem Link.exactAt (l : Link p x y f) (pa : p ≤ a) (ref : Match a x y r)
    (large : ∀ n, ∃ i, n < x i) : Match a y x f := by
  obtain ⟨b,m⟩ := l.high
  have val (i) (e : a < x i) : a < y (r i) := by rwa [ref.eq i e]
  have pos (i) (e : a < x i) := Nat.lt_of_le_of_lt pa (val i e)
  have fix (i) (e : a < x i) : f (r i) = i :=
    Trace.rigid (x := x) (a := a) (b := max a b) (f := fun j => f (r j))
      (fun j h => Nat.lt_of_lt_of_le (val j h) (l.le _ (pos j h)))
      (fun j k h u t => l.order _ _ (pos j h) (pos k u) (ref.order j k h u t))
      ((ref.up (Nat.le_max_left ..)).comp (m.up (Nat.le_max_right ..))) large i e
  refine ⟨?_,fun i j u v => l.order i j (by omega) (by omega),
    fun i e => ⟨_,val i e,fix i e⟩⟩
  intro j h
  obtain ⟨i,e,rfl⟩ := ref.onto j h
  rw [fix i e,ref.eq i e]

/-- Even an extra high position in the middle would have to occupy
the image of one of the matched positions. -/
theorem Link.split (l : Link p x y f) (m : Link p y z g) (pa : p ≤ a)
    (all : Match a z x (fun i => f (g i))) :
    Match a y x f ∧ Match a z y g := by
  have mid (i) (e : a < z i) : y (g i) = z i := by
    have u := m.le i (by omega)
    have v := l.le (g i) (by omega)
    have w := all.eq i e
    omega
  have onto (j) (h : a < y j) : ∃ i, a < z i ∧ g i = j := by
    have u := l.le j (by omega)
    obtain ⟨i,e,t⟩ := all.onto (f j) (by omega)
    have h' := mid i e
    refine ⟨i,e,?_⟩
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun lt =>
        Nat.ne_of_lt (l.order _ _ (by omega : p < y j) (by omega) lt) t.symm
    · exact Nat.le_of_not_gt fun lt =>
        Nat.ne_of_lt (l.order _ _ (by omega) (by omega : p < y j) lt) t
  refine ⟨⟨?_,fun i j u v => l.order i j (by omega) (by omega),?_⟩,
    mid,fun i j u v => m.order i j (by omega) (by omega),onto⟩
  · intro j h
    obtain ⟨i,e,rfl⟩ := onto j h
    exact (all.eq i e).trans (mid i e).symm
  · intro j h
    obtain ⟨i,e,t⟩ := all.onto j h
    exact ⟨g i,by rwa [mid i e],t⟩

end Directed
