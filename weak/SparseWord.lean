import SparseOrbit

/-! One budget for all sparse words, even *before* a continuation of
    arbitrary length, with arbitrary letters, that reaches a finite exit. -/
namespace Interval.Sparse
open WeakCL T RankProof
variable {r x y a : T} {b c m n k : Nat} {xs : List T}

/-- At most k positions need differ from the reset up to conversion.
    The existential choice of those positions involves no equality test. -/
inductive Few (r : T) : Nat → List T → Prop where
  | nil {k : Nat} : Few r k []
  | keep {k : Nat} {a : T} {xs : List T} : Conv a r → Few r k xs → Few r k (a :: xs)
  | spend {k : Nat} {a : T} {xs : List T} : Few r k xs → Few r (k+1) (a :: xs)

private theorem expand (h : Profile m x) (l : m ≤ n) : Profile n x := by
  induction x with
  | app _ _ ih _ => exact ⟨up h.1 l,ih h.2.1,h.2.2.mono l⟩
  | _ => exact up h l

private theorem top (h : Profile m x) : Rep m x := by
  cases x with
  | app => exact h.1
  | _ => exact h

private theorem initialProfile (x : T) : ∃ m, Profile m x := by
  obtain ⟨m,h⟩ := Whole.finiteTree x
  refine ⟨m,?_⟩
  induction x with
  | app _ _ ih _ => exact ⟨h.top.rep,ih h.2.1,h.2.2.top⟩
  | _ => exact h.top.rep

/-- Only an exceptional letter calls for a new orbit bound. -/
private noncomputable def grow (r : T) (c m : Nat) :=
  max (m+1) (Classical.choose (uniformOrbit r (m+1) c))

private noncomputable def limit (r : T) (c : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k+1, m => limit r c k (grow r c m)

private theorem growth (r : T) (c m : Nat) : m+1 ≤ grow r c m :=
  Nat.le_max_left ..

private theorem limit_ge (r : T) (c k m : Nat) : m ≤ limit r c k m := by
  induction k generalizing m with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_of_lt (growth r c m)) (ih _)

private theorem earlier (x : T) (xs : List T) (f : Future b (xs.foldl T.app x)) :
    Future b x := by
  induction xs generalizing x with
  | nil => exact f
  | cons a xs ih => exact Future.before a (ih (x ⬝ a) f)

/-- Keep every prefix class. The next input either stays on the
    current orbit or pays for one new finite set of starting classes. -/
private theorem scan
    (poolExit : ∀ u, Future b u → ∃ j, Rep c (orbit r u j))
    (few : Few r k xs) (inputs : ∀ a ∈ xs, Source b a)
    (l : b ≤ m) (p : Profile m x) (h : Stays r c m x)
    (e : Future b (xs.foldl T.app x)) :
    Profile (limit r c k m) (xs.foldl T.app x) := by
  induction few generalizing x m with
  | nil => exact expand p (limit_ge ..)
  | @keep k a xs same _ ih =>
    have d := h.next same
    obtain ⟨j,g⟩ := poolExit _ (earlier (x ⬝ a) xs e)
    have t : Rep m (x ⬝ a) := d 0 j (Nat.zero_le _) g
    obtain ⟨src,rest⟩ := List.forall_mem_cons.mp inputs
    exact ih rest l ⟨t,p,src.mono l⟩ d e
  | @spend k a xs _ ih =>
    obtain ⟨src,rest⟩ := List.forall_mem_cons.mp inputs
    have t := appRep (top p) (src.mono l).rep
    have d := Classical.choose_spec (uniformOrbit r (m+1) c) _ t
    have g := growth r c m
    have le := Nat.le_of_lt g
    have q : Profile (grow r c m) (x ⬝ a) :=
      expand ⟨t,expand p (Nat.le_succ _),src.mono (Nat.le_trans l (Nat.le_succ _))⟩ g
    exact ih rest (Nat.le_trans l le) q (d.up (Nat.le_max_right ..)) e

theorem sparseProfile (reset : Reset r) (p : T) (b k : Nat) :
    ∃ n, ∀ xs : List T, Few r k xs → (∀ a ∈ xs, Source b a) →
      Future b (xs.foldl T.app p) → Profile n (xs.foldl T.app p) := by
  obtain ⟨c,d⟩ := exitBound b reset
  obtain ⟨i,g⟩ := initialProfile p
  obtain ⟨j,h⟩ := uniformOrbit r i c
  let m := max b (max i j)
  have a : b ≤ m := Nat.le_max_left ..
  have u : i ≤ m := by unfold m; omega
  have v : j ≤ m := by unfold m; omega
  exact ⟨limit r c k m,fun _ f z => scan d f z a (expand g u) ((h _ (top g)).up v)⟩

/-- The application up to the specified cut has bounded source. The remaining
    word ys is wholly unrestricted. The literal exit is in a fixed pool. -/
theorem sparse (reset : Reset r) (p : T) (b k : Nat) :
    ∃ n, ∀ xs : List T, Few r k xs → (∀ a ∈ xs, Source b a) →
      ∀ (ys : List T) (e : T), e ∈ pool b →
        Red (ys.foldl T.app (xs.foldl T.app p)) e → Source n (xs.foldl T.app p) := by
  obtain ⟨m,g⟩ := sparseProfile reset p b k
  obtain ⟨n,h⟩ := profileBound m
  exact ⟨n,fun xs f z ys e u d => h _ (g xs f z ⟨ys,e,u,d⟩)⟩

end Interval.Sparse
