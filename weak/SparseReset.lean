import SpineSource

/-! Replace disjoint subtrees by a reset. A mark supplying a proper
    prefix of a redex can take all remaining arguments at once. -/
namespace Interval.Sparse
open WeakCL T RankProof

variable {r x y z t : T} {b n : Nat}

def Reset (r : T) := ∀ u, Red (r ⬝ u) r

inductive Erase (r : T) : T → T → Prop
  | mark {x : T} : Erase r x r
  | k : Erase r K K
  | s : Erase r S S
  | i : Erase r T.I T.I
  | free {i : Nat} : Erase r (.var i) (.var i)
  | app {x y a c : T} : Erase r x y → Erase r a c → Erase r (x ⬝ a) (y ⬝ c)

theorem Erase.same (x : T) : Erase r x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => exact .free
  | app _ _ f a => exact .app f a

theorem Erase.step (reset : Reset r) (e : Step true x y) (p : Erase r x z) :
    ∃ t, Red z t ∧ Erase r y t := by
  induction e generalizing z with
  | left _ ih =>
    cases p with
    | mark => exact ⟨_,.refl,.mark⟩
    | app f a =>
      obtain ⟨_,g,d⟩ := ih f
      exact ⟨_,g.left _,.app d a⟩
  | right _ ih =>
    cases p with
    | mark => exact ⟨_,.refl,.mark⟩
    | app f a =>
      obtain ⟨_,g,d⟩ := ih a
      exact ⟨_,g.right _,.app f d⟩
  | i _ =>
    cases p with
    | mark => exact ⟨_,.refl,.mark⟩
    | app f a =>
      cases f with
      | mark => exact ⟨_,reset _,.mark⟩
      | i => exact ⟨_,.single (.i rfl),a⟩
  | k =>
    cases p with
    | mark => exact ⟨_,.refl,.mark⟩
    | app f _ =>
      cases f with
      | mark => exact ⟨_,reset _,.mark⟩
      | app l a =>
        cases l with
        | mark => exact ⟨_,((reset _).left _).trans (reset _),.mark⟩
        | k => exact ⟨_,.single .k,a⟩
  | s =>
    cases p with
    | mark => exact ⟨_,.refl,.mark⟩
    | app f c =>
      cases f with
      | mark => exact ⟨_,reset _,.mark⟩
      | app l a =>
        cases l with
        | mark => exact ⟨_,((reset _).left _).trans (reset _),.mark⟩
        | app u v =>
          cases u with
          | mark =>
            exact ⟨_,(((reset _).left _).left _).trans
              (((reset _).left _).trans (reset _)),.mark⟩
          | s => exact ⟨_,.single .s,.app (.app v c) (.app a c)⟩

theorem Erase.project (reset : Reset r) (d : Red x y) (p : Erase r x z) :
    ∃ t, Red z t ∧ Erase r y t := by
  induction d generalizing z with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,a,h⟩ := Erase.step reset e p
    obtain ⟨_,c,g⟩ := ih h
    exact ⟨_,a.trans c,g⟩

/-- There are finitely many readings of a fixed literal exit. -/
theorem Erase.finite (r x : T) : ∃ m, ∀ y, Erase r x y → y ∈ pool m := by
  obtain ⟨b,h⟩ := covered r
  have atomic (a : T) (only : ∀ y, Erase r a y → y = r ∨ y = a) :
      ∃ m, ∀ y, Erase r a y → y ∈ pool m := by
    obtain ⟨i,m⟩ := covered a
    refine ⟨max b i,?_⟩
    intro y e
    rcases only y e with rfl|rfl
    · exact pool_mono (Nat.le_max_left ..) h
    · exact pool_mono (Nat.le_max_right ..) m
  induction x with
  | app _ _ f a =>
    obtain ⟨i,u⟩ := f
    obtain ⟨j,v⟩ := a
    refine ⟨max b (max i j + 1),?_⟩
    intro y e
    cases e with
    | mark => exact pool_mono (Nat.le_max_left ..) h
    | app l d =>
      exact pool_mono (Nat.le_max_right ..) (poolApp
        (pool_mono (Nat.le_max_left ..) (u _ l)) (pool_mono (Nat.le_max_right ..) (v _ d)))
  | K | S | I | var =>
    apply atomic
    intro y e
    cases e <;> simp

def orbit (r x : T) : Nat → T
  | 0 => x
  | n+1 => orbit r x n ⬝ r

/-- Allow arbitrary later inputs, with no budget on them. -/
def Future (b : Nat) (x : T) :=
  ∃ (ys : List T) (e : T), e ∈ pool b ∧ Red (ys.foldl T.app x) e

theorem Future.before (a : T) (h : Future b (x ⬝ a)) : Future b x := by
  obtain ⟨ys,e,m,p⟩ := h
  exact ⟨a :: ys,e,m,p⟩

theorem orbit_add (r x : T) (n m : Nat) :
    orbit r x (n+m) = orbit r (orbit r x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (· ⬝ r) ih

theorem Erase.tail (x : T) (ys : List T) :
    Erase r (ys.foldl T.app x) (orbit r x ys.length) := by
  suffices ∀ y, Erase r x y → Erase r (ys.foldl T.app x) (orbit r y ys.length)
    from this _ (.same x)
  induction ys generalizing x with
  | nil => exact fun _ h => h
  | cons a ys ih =>
    intro y h
    rw [List.length_cons, Nat.add_comm, orbit_add]
    exact ih (x ⬝ a) (y ⬝ r) (.app h .mark)

/-- A common finite pool suffices after replacing the entire suffix. -/
theorem exitBound (b : Nat) (reset : Reset r) :
    ∃ c, ∀ x, Future b x → ∃ j, Rep c (orbit r x j) := by
  obtain ⟨c,h⟩ := Whole.uniform (pool b) (fun e n => ∀ y, Erase r e y → y ∈ pool n)
    (fun _ _ _ l p y e => pool_mono l (p y e)) (Erase.finite r)
  refine ⟨c,?_⟩
  rintro x ⟨ys,e,m,d⟩
  obtain ⟨u,p,f⟩ := Erase.project reset d (Erase.tail x ys)
  exact ⟨ys.length,u,h e m u f,p.conv⟩

end Interval.Sparse
