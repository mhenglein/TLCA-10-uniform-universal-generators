import ListLift

/-! Simultaneous evolution of all conversion classes at a fixed length.
The predicates below are mathematical sets. Decidability of weak
convertibility and a computable bound on the classes are not needed. -/
namespace ParallelInput
open WeakCL T RankProof Interval Interval.Sparse

def classes (b : Nat) (x : T) : Nat → T → Prop
  | 0, t => Conv t x
  | n+1, t => ∃ u v, classes b x n u ∧ Rep b v ∧ Conv t (u ⬝ v)

def GoodAt (b c : Nat) (x : T) (n : Nat) :=
  ∀ t, classes b x n t → Rep c t

variable {b c m n i j : Nat} {x y f t u v : T}

theorem classes.conv (h : classes b x n t) (q : Conv u t) : classes b x n u := by
  cases n with
  | zero => exact q.trans h
  | succ _ =>
    obtain ⟨_,_,g,p,r⟩ := h
    exact ⟨_,_,g,p,q.trans r⟩

theorem classes.start (h : classes b x n t) (q : Conv x y) : classes b y n t := by
  induction n generalizing t with
  | zero => exact Conv.trans h q
  | succ n ih =>
    obtain ⟨_,_,g,p,r⟩ := h
    exact ⟨_,_,ih g,p,r⟩

theorem classes.letter (h : classes b x n t) (p : Rep b v) :
    classes b x (n+1) (t ⬝ v) := ⟨_,_,h,p,.refl _⟩

theorem classes.paired (f : T) (h : classes b x n t) :
    ∃ y, Pair f b (orbit f x n) y ∧ Conv t y := by
  induction n generalizing t with
  | zero => exact ⟨_,Pair.same _ _ _,h⟩
  | succ n ih =>
    obtain ⟨_,_,g,⟨_,m,d⟩,r⟩ := h
    obtain ⟨_,l,s⟩ := ih g
    exact ⟨_,.app l (.tag m),r.trans (s.app d)⟩

/-- A single literal exit bounds every word at that length. -/
theorem atExit (hf : Retains f) (r : Red (orbit f x n) t) (m : t ∈ pool b) :
    GoodAt b (b+nodes t) x n := by
  intro u h
  obtain ⟨_,g,e⟩ := h.paired f
  obtain ⟨_,q,_,l,p⟩ := smallLift hf g r m
  exact ⟨_,pool_mono (Nat.add_le_add_left l _) p.bound,e.trans q.conv⟩

theorem initial (h : Rep b x) (n : Nat) : GoodAt b (b+n) x n := by
  induction n with
  | zero => exact fun _ g => Represented.conv h g
  | succ n ih =>
    rintro t ⟨u,v,g,p,r⟩
    exact Represented.conv (appRep (ih u g) (up p (Nat.le_add_right b n))) r

theorem repeatAt (e : classes b x i = classes b x j) (k : Nat) :
    classes b x (i+k) = classes b x (j+k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    exact congrArg (fun f t => ∃ u v, f u ∧ Rep b v ∧ Conv t (u ⬝ v)) ih

theorem cycle (h : Rep b x) (lt : i < j) (e : classes b x i = classes b x j) :
    ∀ n, GoodAt b (b+j) x n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n ≤ j
    · exact fun t p => up (initial h n t p) (Nat.add_le_add_left l b)
    · intro t p
      have s := repeatAt e (n-j)
      rw [show j+(n-j) = n by omega] at s
      rw [← s] at p
      exact ih _ (by omega) t p

private def Many (p : Nat → Prop) := ∀ k, ∃ i, k < i ∧ p i

/-- Retain unboundedly many indices agreeing on a finite list of tests. -/
private theorem thin (b : Nat) (x : T) (ts : List T) {p : Nat → Prop} (h : Many p) :
    ∃ q, Many q ∧ (∀ i, q i → p i) ∧
      ∀ i j, q i → q j → ∀ t ∈ ts, classes b x i t ↔ classes b x j t := by
  induction ts with
  | nil => exact ⟨p,h,fun _ g => g,by simp⟩
  | cons a ts ih =>
    obtain ⟨q,f,g,d⟩ := ih
    by_cases u : Many (fun i => q i ∧ classes b x i a)
    · refine ⟨_,u,fun i hi => g i hi.1,?_⟩
      intro i j hi hj t m
      rcases List.mem_cons.mp m with rfl | l
      · exact iff_of_true hi.2 hj.2
      · exact d i j hi.1 hj.1 t l
    · have th : Many (fun i => q i ∧ ¬ classes b x i a) := by
        apply Classical.byContradiction
        intro lose
        apply u
        intro k
        apply Classical.byContradiction
        intro stop
        apply lose
        intro l
        obtain ⟨i,le,w⟩ := f (max k l)
        exact ⟨i,by omega,w,fun e => stop ⟨i,by omega,w,e⟩⟩
      refine ⟨_,th,fun i hi => g i hi.1,?_⟩
      intro i j hi hj t m
      rcases List.mem_cons.mp m with rfl | l
      · exact iff_of_false hi.2 hj.2
      · exact d i j hi.1 hj.1 t l

private theorem included (g : GoodAt b c x i)
    (h : ∀ t ∈ pool c, classes b x i t → classes b x j t) :
    ∀ t, classes b x i t → classes b x j t := by
  intro t p
  obtain ⟨a,m,e⟩ := g t p
  exact (h a m (p.conv e.symm)).conv e

/-- Uniformly bound every prefix preceding any bounded set of classes.
No individual word at an earlier length is required to have an exit. -/
theorem goodPrefixes (h : Rep b x) (c : Nat) :
    ∃ m, ∀ i j, i ≤ j → GoodAt b c x j → GoodAt b m x i := by
  by_cases many : Many (GoodAt b c x)
  · obtain ⟨q,g,p,e⟩ := thin b x (pool c) many
    obtain ⟨i,_,hi⟩ := g 0
    obtain ⟨j,lt,hj⟩ := g i
    have same : classes b x i = classes b x j := by
      funext t
      exact propext ⟨included (p i hi) (fun a l => (e i j hi hj a l).mp) t,
        included (p j hj) (fun a l => (e i j hi hj a l).mpr) t⟩
    exact ⟨_,fun r _ _ _ => cycle h lt same r⟩
  · apply Classical.byContradiction
    intro no
    apply many
    intro k
    apply Classical.byContradiction
    intro stop
    apply no
    refine ⟨b+k,?_⟩
    intro i j l g t a
    have hj : j ≤ k := Nat.le_of_not_gt (fun lt => stop ⟨_,lt,g⟩)
    exact up (initial h i t a) (by omega)

end ParallelInput
