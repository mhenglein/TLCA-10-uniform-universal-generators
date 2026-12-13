import ClockBox
import Register

/-! The clock of Theorem 20.1. Bounded observations of the actual
    program on reset inputs force infinitely many ordinary iterates
    to have one and the same finite reduct. -/
namespace Clock
open WeakCL T Presentation Presentation.Choice Four
open Machine (E v lam lam_closed fire x4)
open Register (B)
variable {D t x y : T}

def iter (D t : T) : Nat → T
  | 0 => t
  | n+1 => D ⬝ iter D t n

def Recurs (D t : T) :=
  ∃ e, ∀ m : Nat, ∃ n, m ≤ n ∧ Red (iter D t n) e

def body : E 5 := v 4 ◆ v 4 ◆ v 3 ◆ (v 3 ◆ v 2) ◆ (v 0 ◆ v 1)
def state (D t q : T) := lam body ⬝ lam body ⬝ D ⬝ t ⬝ q
def branch (D t : T) := state D t I

theorem codeClosed : (lam body).Closed true :=
  lam_closed body ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,trivial⟩,trivial,trivial⟩

theorem closed (d : D.Closed true) (s : t.Closed true) : (branch D t).Closed true :=
  ⟨⟨⟨⟨codeClosed,codeClosed⟩,d⟩,s⟩,rfl⟩

private def args (D t q x : T) : Fin 5 → T := Fin.cases x (x4 (lam body) D t q)

theorem update (D t q x : T) : Red (state D t q ⬝ x) (state D (D ⬝ t) (x ⬝ q)) :=
  fire body (args D t q x)

theorem bracket (D t q : T) :
    Red (state D t q)
      (box (S ⬝ (S ⬝ (K ⬝ lam body) ⬝ (K ⬝ lam body)) ⬝ (K ⬝ D))
        (K ⬝ D) (S ⬝ I ⬝ (K ⬝ q)) t) :=
  fire (bindOne body) (x4 (lam body) D t q)

theorem iterShift (D t : T) (n : Nat) : iter D (D ⬝ t) n = iter D t (n+1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (D ⬝ ·) ih

theorem history (D t q : T) (l : List T) :
    ∃ u, Red (l.foldl T.app (state D t q)) (state D (iter D t l.length) u) := by
  induction l generalizing t q with
  | nil => exact ⟨q,.refl⟩
  | cons x l ih =>
    obtain ⟨u,p⟩ := ih (D ⬝ t) (x ⬝ q)
    rw [iterShift] at p
    exact ⟨u,(Silent.liftArgs (update D t q x) l).trans p⟩

def inputs (D t : T) (n : Nat) := (List.replicate n B).foldl T.app (branch D t)

theorem marked (D t : T) (n : Nat) :
    ∃ a b c, Red (inputs (paint D) (paint t) n) (box a b c (paint (iter D t n))) := by
  obtain ⟨u,p⟩ := history (paint D) (paint t) I (List.replicate n B)
  have h : ∀ j, iter (paint D) (paint t) j = paint (iter D t j) := by
    intro j
    induction j with
    | zero => rfl
    | succ _ ih => exact congrArg (paint D ⬝ ·) ih
  rw [List.length_replicate,h] at p
  exact ⟨_,_,_,p.trans (bracket _ _ _)⟩

theorem unmark (D t : T) (n : Nat) :
    erase (inputs (paint D) (paint t) n) = inputs D t n := by
  have aux (l : List T) (u : T) :
      erase (l.foldl T.app u) = (l.map erase).foldl T.app (erase u) := by
    induction l generalizing u with
    | nil => rfl
    | cons x _ ih => exact ih (u ⬝ x)
  have h : erase B = B := eraseClosed Register.branches.2
  simp only [inputs,aux,List.map_replicate,h,branch,state,erase,
    eraseClosed codeClosed,erasePaint]

theorem recover (p : Red (inputs D t n) y) :
    ∃ w z, erase w = y ∧ Output w z ∧ Red (iter D t n) (erase z) := by
  obtain ⟨_,_,_,r⟩ := marked D t n
  rw [← unmark D t n] at p
  obtain ⟨w,z,e,h,d⟩ := extract r (painted _) p
  rw [erasePaint] at d
  exact ⟨_,_,e,h,d⟩

/-- Infinite pigeonhole, in the form used for both finite lists. -/
theorem frequent {P : Nat → T → Prop} (xs : List T)
    (p : ∀ m : Nat, ∃ n, m ≤ n ∧ ∃ x ∈ xs, P n x) :
    ∃ x, ∀ m : Nat, ∃ n, m ≤ n ∧ P n x := by
  classical
  induction xs with
  | nil =>
    obtain ⟨_,_,_,g,_⟩ := p 0
    cases g
  | cons a l ih =>
    by_cases q : ∀ m : Nat, ∃ n, m ≤ n ∧ P n a
    · exact ⟨a,q⟩
    obtain ⟨k,r⟩ := Classical.not_forall.mp q
    apply ih
    intro m
    obtain ⟨n,e,x,h,g⟩ := p (max k m)
    rcases List.mem_cons.mp h with rfl | v
    · exact (r ⟨n, Nat.le_trans (Nat.le_max_left _ _) e,g⟩).elim
    · exact ⟨n,Nat.le_trans (Nat.le_max_right _ _) e,x,v,g⟩

/-- One fixed endpoint at unboundedly many times suffices. -/
theorem atOne (p : ∀ m : Nat, ∃ n, m ≤ n ∧ Red (inputs D t n) y) : Recurs D t := by
  obtain ⟨ws,f⟩ := fibers y
  obtain ⟨w,q⟩ := frequent
    (P := fun n w => ∃ z, Output w z ∧ Red (iter D t n) (erase z)) ws (by
      intro m
      obtain ⟨n,h,r⟩ := p m
      obtain ⟨w,z,e,g,d⟩ := recover r
      exact ⟨n,h,w,f w e,z,g,d⟩)
  obtain ⟨_,_,z,g,_⟩ := q 0
  refine ⟨erase z,fun m => ?_⟩
  obtain ⟨n,h,z',g',d⟩ := q m
  exact ⟨n,h,(unique g' g) ▸ d⟩

/-- Lemma 20.3, with the finite set chosen before the times. -/
theorem recurrence (ys : List T)
    (p : ∀ m : Nat, ∃ n, m ≤ n ∧ ∃ y ∈ ys, Red (inputs D t n) y) : Recurs D t := by
  obtain ⟨_,q⟩ := frequent (P := fun n u => Red (inputs D t n) u) ys p
  exact atOne q

/-- In the opposite direction, the second slot resets to B as soon
    as a single reset instruction has arrived. -/
theorem resets (D t q : T) (n : Nat) :
    Red ((List.replicate (n+1) B).foldl T.app (state D t q))
      (state D (iter D t (n+1)) B) := by
  have one (t q : T) : Red (state D t q ⬝ B) (state D (D ⬝ t) B) :=
    (update D t q B).trans ((Register.reset _).right _)
  induction n generalizing t q with
  | zero => exact one t q
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    have p := ih (D ⬝ t) B
    rw [iterShift] at p
    exact (Silent.liftArgs (one t q) _).trans p

/-- Infinitely many visits to a finite list are equivalent to repeated
    visits to one explicit output form. This concerns the ordinary
    program on reset inputs, before adding any choice symbol. -/
theorem iffBounded (D t : T) : Recurs D t ↔
    ∃ ys : List T, ∀ m : Nat, ∃ n, m ≤ n ∧ ∃ y ∈ ys, Red (inputs D t n) y := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨[state D e B],fun m => ?_⟩
    obtain ⟨n,u,v⟩ := h (m+1)
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨n+1,by omega,_,List.mem_singleton.mpr rfl,
        (resets D t I n).trans ((v.right _).left _)⟩
  · rintro ⟨ys,h⟩
    exact recurrence ys h

theorem empty (D t : T) : inputs D t 0 = branch D t := rfl

theorem positive (t : T) : Recurs I t := by
  refine ⟨t,fun m => ⟨m,Nat.le_refl _,?_⟩⟩
  induction m with
  | zero => exact .refl
  | succ m ih => exact .cons (.i rfl) ih

def height : T → Nat
  | .app _ a => height a + 1
  | _ => 0

theorem retained (p : Red (iter K t n) y) : n ≤ height y := by
  induction n generalizing y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have one {a z : T} (r : Red (K ⬝ a) z) : ∃ b, z = K ⬝ b ∧ Red a b := by
      generalize e : K ⬝ a = u at r
      induction r generalizing a with
      | refl => exact ⟨_,e.symm,.refl⟩
      | cons s _ next =>
        subst_vars
        cases s with
        | left h => cases h
        | right d =>
          obtain ⟨b,f,h⟩ := next rfl
          exact ⟨b,f,.cons d h⟩
    obtain ⟨z,rfl,q⟩ := one p
    exact Nat.succ_le_succ (ih q)

theorem negative (t : T) : ¬ Recurs K t := by
  rintro ⟨e,h⟩
  obtain ⟨n,l,r⟩ := h (height e+1)
  have := retained r
  omega

def loopBody : E 1 := .lit K ◆ (v 0 ◆ v 0)
def seed := lam loopBody ⬝ lam loopBody

theorem chain (n : Nat) : Red (iter K seed n) (iter K seed (n+1)) := by
  induction n with
  | zero => exact fire loopBody (fun _ => lam loopBody)
  | succ n ih => exact ih.right K

theorem control : seed.Closed true ∧ (∀ n, Red (iter K seed n) (iter K seed (n+1))) ∧
    ¬ ∃ ys : List T, ∀ m : Nat, ∃ n, m ≤ n ∧ ∃ y ∈ ys, Red (inputs K seed n) y := by
  have c := lam_closed loopBody ⟨trivial,trivial,trivial⟩
  exact ⟨⟨c,c⟩,chain,fun p => negative seed ((iffBounded K seed).mpr p)⟩

end Clock
