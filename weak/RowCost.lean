import RowGuard

/-! Every mark newly printed is charged to a protected layer of a
    counter. Only a saturated printer and its sealed output can use
    that discount. This applies also to arbitrary open starting terms. -/
namespace Signal
open WeakCL Key
variable {n : Nat} {p : Program n}

def price : Key n → Nat
  | .mark => 1
  | _ => 0

def marks : T n → Nat
  | .sym a => price a
  | .var _ => 0
  | .app a b => marks a + marks b

inductive Cost (p : Program n) : T n → Nat → Prop
  | sym (a) : Cost p (♯a) (price a)
  | var (i) : Cost p (.var i) 0
  | app {a b i j} : Cost p a i → Cost p b j → Cost p (a ⋄ b) (i+j)
  | printing {w y i j k m} : Prefix m w → Cost p w i → Cost p y j → i+j ≤ k+m →
      Cost p (♯emit ⋄ w ⋄ y) k
  | locked {w y i j k m} : Guard p m w → Cost p w i → Cost p y j → i+j ≤ k+m →
      Cost p (♯box ⋄ w ⋄ y) k

variable {a b w y x z : T n} {i j k m : Nat}

theorem initialCost (p : Program n) (x : T n) : Cost p x (marks x) := by
  induction x with
  | sym a => exact .sym a
  | var a => exact .var a
  | app _ _ h g => exact .app h g

def Fits (p : Program n) (y : T n) (k : Nat) := ∃ j, j ≤ k ∧ Cost p y j

theorem Cost.fits (a : Cost p x i) (h : i ≤ j) : Fits p x j := ⟨_,h,a⟩

theorem Cost.keep (a : Cost p x i) : Fits p x i := a.fits (Nat.le_refl _)

theorem Cost.print (g : Prefix m w) (u : Cost p w i) (v : Cost p y j)
    (h : i+j ≤ k+m) (a : Key n) :
    Fits p (♯emit ⋄ (♯pay ⋄ w) ⋄ (♯cell ⋄ ♯a ⋄ y)) k := by
  have ha : price a ≤ 1 := by cases a <;> simp [price]
  simp only [price] at ha
  exact Cost.keep (.printing (.more g) (.app (.sym _) u) (.app (.app (.sym _) (.sym _)) v)
    (by simp only [price]; omega))

theorem Cost.build (g : Prefix m w) (u : Cost p w i) (v : Cost p y j)
    (h : i+j ≤ k+m) : Fits p (♯emit ⋄ (♯pay ⋄ w) ⋄ (y ⋄ ♯merge)) k :=
  Cost.keep (.printing (.more g) (.app (.sym _) u) (.app v (.sym _))
    (by simp only [price]; omega))

theorem Cost.finish (g : Prefix m w) (u : Cost p w i) (v : Cost p y j)
    (h : i+j ≤ k+m) : Fits p (♯box ⋄ (♯choose ⋄ w ⋄ ♯Key.nil) ⋄ (y ⋄ ♯top)) k :=
  Cost.keep (.locked (.picking (i := 0) g) (.app (.app (.sym _) u) (.sym _)) (.app v (.sym _))
    (by simp only [price]; omega))

theorem Cost.zeros_cost (u : Cost p a i) (d : Nat) : Cost p (zeros d a) i := by
  induction d with
  | zero => exact u
  | succ _ ih =>
    have r := Cost.app (.sym (bit false)) ih
    simpa only [price,Nat.zero_add,zeros] using r

theorem execCost (op : Cmd n) (u : Cost p a i) (v : Cost p b j) (s : Cost p w k) :
    Fits p (execute op a b w) (price (state p.start) + i + j + k) := by
  cases op with
  | swap q =>
    exact (Cost.app (.app (.app (.sym (state q)) v) u) s).fits
      (by simp only [price]; omega)
  | push x q =>
    exact (Cost.app (.app (.app (.sym (state q)) (.app (.sym (bit x)) u)) v) s).fits
      (by simp only [price]; omega)
  | pad d q =>
    exact (Cost.app (.app (.app (.sym (state q)) (u.zeros_cost d)) v) s).keep
  | pop e f t =>
    exact (Cost.app (.app (.app (.app (.app u (.app (.sym (state e)) (.sym Key.nil)))
      (.sym (state f))) (.sym (state t))) v) s).fits (by simp only [price]; omega)
  | pulse q =>
    exact (Cost.app s (.app (.app (.sym (state q)) u) v)).fits (by simp only [price]; omega)

set_option maxHeartbeats 700000 in
theorem Cost.step (h : Cost p x k) (e : Step p x y) : Fits p y k := by
  induction h generalizing y with
  | sym => cases e
  | var => cases e
  | printing g u v h l r =>
    cases e with
    | print a => exact Cost.print g u v h a
    | build => exact Cost.build g u v h
    | finish => exact Cost.finish g u v h
    | right e =>
      obtain ⟨_,le,z⟩ := r e
      exact Cost.keep (.printing g u z (by omega))
    | left e =>
      cases e with
      | left e => cases e
      | right e =>
        obtain ⟨_,le,z⟩ := l e
        exact Cost.keep (.printing (g.step e) z v (by omega))
  | locked g u v h l r =>
    cases e with
    | right e =>
      obtain ⟨_,le,z⟩ := r e
      exact Cost.keep (.locked g u z (by omega))
    | left e =>
      cases e with
      | left e => cases e
      | right e =>
        obtain ⟨_,le,z⟩ := l e
        exact Cost.keep (.locked (g.step e) z v (by omega))
  | app h v l r =>
    cases e with
    | left e =>
      obtain ⟨_,le,z⟩ := l e
      exact (Cost.app z v).fits (by omega)
    | right e =>
      obtain ⟨_,le,z⟩ := r e
      exact (Cost.app h z).fits (by omega)
    | print a =>
      cases h with | app h u =>
        cases h
        exact Cost.print (.zero _) u v (by simp [price]) a
    | build =>
      cases h with | app h u =>
        cases h
        exact Cost.build (.zero _) u v (by simp [price])
    | finish =>
      cases h with | app h u =>
        cases h
        exact Cost.finish (.zero _) u v (by simp [price])
    | inc =>
      cases h with | app h u =>
        cases h
        exact (Cost.app (.sym frame) (.app (.app (.sym choose) u) (.app (.sym (bit false)) v))).fits (by simp only [price]; omega)
    | beginRun =>
      cases h with | app h u =>
        cases h
        exact (Cost.app (.app (.app (.sym (state p.start)) v) (.sym Key.nil)) u).fits (by simp only [price]; omega)
    | more =>
      cases h with | app h u =>
        cases h
        exact (Cost.app v u).fits (by simp only [price]; omega)
    | done =>
      exact (Cost.sym Key.unit).fits (by simp only [price]; omega)
    | empty =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h
          exact (t).fits (by simp only [price]; omega)
    | zero =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h with | app h s =>
            cases h
            exact (Cost.app u s).fits (by simp only [price]; omega)
    | one =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h with | app h s =>
            cases h
            exact (Cost.app v s).fits (by simp only [price]; omega)
    | run =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h
          exact execCost _ t u v
    | pop =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h
          exact (Cost.app (.app v t) u).fits (by simp only [price]; omega)
    | join1 =>
      cases h with | app h u =>
        cases h
        exact (Cost.app v (.app (.sym Key.take) u)).fits (by simp only [price]; omega)
    | join2 =>
      cases h with | app h u =>
        cases h with | app h t =>
          cases h
          exact (Cost.app (.app (.sym cell) (.app u t)) v).fits (by simp only [price]; omega)
    | first =>
      cases h with | app h u =>
        cases h
        exact (u).fits (by simp only [price]; omega)

theorem Cost.bound {K b : Nat} (cap : ∀ i ≤ K, Bounded p (initial p i) b)
    (h : Cost p x k) (small : light x ≤ K) :
    marks x ≤ k + light x * (b+K) := by
  induction h with
  | sym a => exact Nat.le_add_right _ _
  | var => exact Nat.zero_le _
  | app u v l r =>
    simp only [marks,light,Nat.add_mul] at small ⊢
    have hl := l (by omega)
    have hr := r (by omega)
    omega
  | printing g u v h l r =>
    simp only [marks,light,Nat.add_mul,Nat.one_mul,price] at small ⊢
    have hl := l (by omega)
    have hr := r (by omega)
    have := g.size
    omega
  | locked g u v h l r =>
    simp only [marks,light,Nat.add_mul,Nat.one_mul,price] at small ⊢
    have hl := l (by omega)
    have hr := r (by omega)
    have := g.bound cap (by omega)
    omega

theorem Cost.path (r : Path p x y) (h : Cost p x k) : Fits p y k := by
  induction r generalizing k with
  | refl => exact h.keep
  | cons e _ ih =>
    obtain ⟨_,le,z⟩ := h.step e
    obtain ⟨_,lt,t⟩ := ih z
    exact t.fits (Nat.le_trans lt le)

/-- No assumptions about the shape, alphabet support or closure of the source. -/
theorem scarce (bad : ¬ Good p) (K : Nat) (x : T n) :
    ∃ B, ∀ y, Path p x y → light y ≤ K → marks y ≤ B := by
  obtain ⟨b,cap⟩ := uniform_bound bad K
  refine ⟨marks x + K * (b+K),fun y r h => ?_⟩
  obtain ⟨j,le,g⟩ := Cost.path r (initialCost p x)
  exact Nat.le_trans (g.bound cap h) (Nat.add_le_add le (Nat.mul_le_mul_right _ h))

end Signal
