import Compiler
import Factors

namespace Presentation
open WeakCL T
variable {n : Nat} {R : Rules n} {x y u v : T}

/- Prefixes headed by K with no arguments, or S with one argument,
   still need at least two arguments. Application to one more argument
   therefore exposes that argument up to conversion. -/
private inductive PartialHead : T → Prop
  | k : PartialHead K
  | s (f : T) : PartialHead (S ⬝ f)

private theorem splitStep (p : PartialHead x) (e : WeakCL.Step true (x ⬝ y) v) :
    ∃ a b, v = a ⬝ b ∧ PartialHead a ∧ Red y b := by
  cases e with
  | k => cases p
  | s => cases p
  | i => cases p
  | right r => exact ⟨_,_,rfl,p,.single r⟩
  | left r =>
    cases p with
    | k => cases r
    | s =>
      cases r with
      | left d => cases d
      | right => exact ⟨_,_,rfl,.s _,.refl⟩

private theorem splitRed (p : PartialHead x) (e : Red (x ⬝ y) v) :
    ∃ a b, v = a ⬝ b ∧ Red y b := by
  generalize h : x ⬝ y = t at e
  induction e generalizing x y with
  | refl => exact ⟨_,_,h.symm,.refl⟩
  | cons r _ ih =>
    subst_vars
    obtain ⟨a,b,g,part,d⟩ := splitStep p r
    obtain ⟨_,_,j,q⟩ := ih part g.symm
    exact ⟨_,_,j,d.trans q⟩

private theorem project (p : PartialHead x) (q : PartialHead u)
    (g : Conv (x ⬝ y) (u ⬝ v)) : Conv y v := by
  obtain ⟨_,a,b⟩ := g
  obtain ⟨_,_,rfl,d⟩ := splitRed p a
  obtain ⟨_,_,h,e⟩ := splitRed q b
  cases h
  exact ⟨_,d,e⟩

private theorem disjoint (x : T) : ¬ Conv S (K ⬝ x) := by
  rintro ⟨_,p,q⟩
  obtain ⟨_,_,rfl,_⟩ := splitRed .k q
  cases p with
  | cons d _ => cases d

def chain (j : Fin n) : Nat → Term n
  | 0 => .sym j
  | i+1 => .sym j ◇ chain j i

theorem chainClosed (j : Fin n) (i : Nat) : (chain j i).Closed := by
  induction i with
  | zero => trivial
  | succ _ h => exact ⟨trivial,h⟩

theorem firstTag (j : Fin n) (h : 2 ≤ R.arity j) :
    Red (image R j) (hold (save (body R j)) S) := by
  simpa only [protect,ite_eq_left h] using unfoldHead R j

theorem nextTag (j : Fin n) (h : 2 ≤ R.arity j) (a : T) :
    Red (image R j ⬝ a) (hold (body R j ⬝ a) (K ⬝ a)) :=
  ((unfoldHead R j).left a).trans (protectStep _ h _ _)

theorem chainSeparated (j : Fin n) (h : 2 ≤ R.arity j) (i k : Nat)
    (g : Conv (translate R (chain j i)) (translate R (chain j k))) : i = k := by
  have nz (a : T) (e : Conv (image R j) (image R j ⬝ a)) : False := by
    have join := ((firstTag j h).conv.symm.trans e).trans (nextTag j h a).conv
    exact disjoint a (project (.s _) (.s _) join)
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ => exact (nz _ g).elim
  | succ i ih =>
    cases k with
    | zero => exact (nz _ g.symm).elim
    | succ k =>
      have join := ((nextTag j h (translate R (chain j i))).conv.symm.trans g).trans
        (nextTag j h (translate R (chain j k))).conv
      exact congrArg Nat.succ (ih _ (project .k .k (project (.s _) (.s _) join)))

/-- A fixed expression with zero or more occurrences of one hole. -/
inductive Pattern (n : Nat) where
  | fixed (t : Term n)
  | hole
  | app (p q : Pattern n)

def Pattern.fill : Pattern n → Term n → Term n
  | .fixed t, _ => t
  | .hole, t => t
  | .app p q, t => p.fill t ◇ q.fill t

def Pattern.uses : Pattern n → Prop
  | .fixed _ => False
  | .hole => True
  | .app p q => p.uses ∨ q.uses

def Uniform (R : Rules n) :=
  ∃ (x : Term n) (p : Pattern n), p.uses ∧ ∀ t, t.Closed → Path R x (p.fill t)

def Pattern.target (R : Rules n) (z : T) : Pattern n → T
  | .fixed t => translate R t
  | .hole => z
  | .app p q => p.target R z ⬝ q.target R z

theorem Pattern.all (p : Pattern n) {t : Term n} (r : Red (translate R t) v) :
    Red (translate R (p.fill t)) (p.target R v) := by
  induction p with
  | hole => exact r
  | fixed => exact .refl
  | app _ _ h g => exact h.app g

theorem Pattern.one (R : Rules n) (v : T) {p : Pattern n} (h : p.uses) :
    ∃ C : Ctx, ∀ t, Red (translate R t) v →
      Red (translate R (p.fill t)) (C.plug (translate R t)) := by
  induction p with
  | hole => exact ⟨.hole,fun _ _ => .refl⟩
  | fixed => cases h
  | app a b f g =>
    rcases h with h|h
    · obtain ⟨c,s⟩ := f h
      exact ⟨.left c (b.target R v),fun t r => (s t r).app (b.all r)⟩
    · obtain ⟨c,s⟩ := g h
      exact ⟨.right (a.target R v) c,fun t r => (a.all r).app (s t r)⟩

def tail (p : Term n) : List (Term n) → Term n
  | [] => p
  | a :: rest => tail (p ◇ a) rest

theorem tailClosed {p : Term n} (h : p.Closed) {l : List (Term n)}
    (g : ∀ a ∈ l, a.Closed) : (tail p l).Closed := by
  induction l generalizing p with
  | nil => exact h
  | cons a _ ih =>
    exact ih (p := p ◇ a) ⟨h,g _ (by simp)⟩ (fun t m => g t (List.mem_cons_of_mem _ m))

theorem tailSlot (R : Rules n) (p a : Term n) (l : List (Term n)) :
    Pending (fun t => t = translate R a) l.length (translate R (tail (p ◇ a) l)) := by
  suffices ∀ (x : Term n) (k : Nat), Pending (fun t => t = translate R a) k (translate R x) →
      Pending (fun t => t = translate R a) (k + l.length) (translate R (tail x l)) from
    by simpa using this (p ◇ a) 0 (.here rfl)
  induction l with
  | nil => exact fun _ _ h => h
  | cons t l ih =>
    intro x k h
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (x ◇ t) (k+1) (.left h)

/-- A fixed argument can be erased by a forward reduction. Only closed
    inputs are required. The trailing arguments are fixed too. -/
def Erases (R : Rules n) :=
  ∃ (p : Term n) (l : List (Term n)) (z : Term n), p.Closed ∧
    (∀ a ∈ l, a.Closed) ∧ ∀ a : Term n, a.Closed → Path R (tail (p ◇ a) l) z

def Separated (R : Rules n) :=
  ∃ a : Nat → Term n, (∀ i, (a i).Closed) ∧
    ∀ i j, Conv (translate R (a i)) (translate R (a j)) → i = j

theorem noUniversal (h : Erases R) (g : Separated R) : ¬ Uniform R := by
  rintro ⟨x,p,u,gen⟩
  obtain ⟨f,l,z,fc,lc,erase⟩ := h
  obtain ⟨a,ac,sep⟩ := g
  obtain ⟨c,one⟩ := Pattern.one R (translate R z) u
  obtain ⟨i,m⟩ := RankProof.covered (translate R x)
  obtain ⟨j,adm⟩ := Interval.admit c
  obtain ⟨k,r⟩ := RankProof.covered (translate R z)
  let b := max i (max j k)
  obtain ⟨d,bound⟩ := Interval.slotBound b c.depth l.length
  have all (t : Nat) : Represented (RankProof.pool d) (translate R (a t)) := by
    let y := tail (f ◇ a t) l
    have out := simulate (erase (a t) (ac t))
    have path := (simulate (gen y (tailClosed (p := f ◇ a t) ⟨fc,ac t⟩ lc))).trans (one y out)
    exact (bound (adm.mono (by unfold b; omega)) (Nat.le_refl _)
      (.ofMem (RankProof.pool_mono (by unfold b; omega) m)) path
      (.pre (.ofMem (RankProof.pool_mono (by unfold b; omega) r)) out)
      (.inr (tailSlot R f (a t) l))).rep
  obtain ⟨N,hN⟩ := Bdd.list (l := RankProof.pool d)
    (p := fun w t => Conv (translate R (a t)) w)
    (fun _ _ => Bdd.unique fun _ _ e f => sep _ _ (e.trans f.symm))
  exact Nat.lt_irrefl N (hN N (all N))

theorem withBinary (h : Erases R) (j : Fin n) (hj : 2 ≤ R.arity j) :
    ¬ Uniform R :=
  noUniversal h ⟨chain j,chainClosed j,chainSeparated j hj⟩

/- A separate route when K is definable. No arity check and no assumption
   that the chosen closed expression translates to the literal K. -/
def HasK (R : Rules n) :=
  ∃ p : Term n, p.Closed ∧ ∀ a b : Term n, Path R (p ◇ a ◇ b) a

def tower (p : Term n) : Nat → Term n
  | 0 => p
  | i+1 => p ◇ tower p i

theorem towerSeparated {p : Term n} (h : ∀ a b : Term n, Path R (p ◇ a ◇ b) a)
    (i j : Nat) (g : Conv (translate R (tower p i)) (translate R (tower p j))) : i = j := by
  let tr := translate R
  have evalK (a b : Term n) : Conv (tr p ⬝ tr a ⬝ tr b) (tr a) :=
    (simulate (h a b)).conv
  have nz (a : Term n) (e : Conv (tr p) (tr p ⬝ tr a)) : False := by
    let y : Term n := .param 0
    have all (v : Term n) : Conv (tr v) (tr a ⬝ tr y) :=
      ((evalK v y).symm.trans ((e.app (.refl _)).app (.refl _))).trans
        ((evalK a v).app (.refl _))
    have clash : Conv (.var 0) (.var 1) := (all y).trans (all (.param 1)).symm
    have eq := clash.normal (by intro _ r; cases r) (by intro _ r; cases r)
    cases eq
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (nz (tower p j) g).elim
  | succ i ih =>
    cases j with
    | zero => exact (nz (tower p i) g.symm).elim
    | succ j =>
      exact congrArg Nat.succ (ih j (((evalK (tower p i) p).symm.trans
        (g.app (.refl (tr p)))).trans (evalK (tower p j) p)))

theorem withK (h : HasK R) : ¬ Uniform R := by
  obtain ⟨p,c,f⟩ := h
  have e : Erases R := ⟨p ◇ p,[],p,⟨c,c⟩,by simp,fun a _ => f p a⟩
  apply noUniversal e
  refine ⟨tower p,?_,towerSeparated f⟩
  intro i
  induction i with
  | zero => exact c
  | succ _ ih => exact ⟨c,ih⟩

/-- Syntactic test for an unused argument in the right side of a rule. -/
def Omits (j : Fin m) : Tree n (Fin m) → Prop
  | .sym _ => True
  | .param i => i ≠ j
  | .app a b => Omits j a ∧ Omits j b

private def changeAt (j : Fin m) (s a : Term n) (i : Fin m) :=
  if i = j then a else s

private theorem absent {j : Fin m} {t : Tree n (Fin m)} (e : Omits j t) (s a : Term n) :
    subst (changeAt j s a) t = subst (fun _ => s) t := by
  induction t with
  | sym => rfl
  | param i => exact ite_eq_right (show i ≠ j from e)
  | app _ _ f g => simp only [subst,f e.1,g e.2]

private theorem closedAll {p : Term n} (h : p.Closed) (m : Nat) :
    (applyAll Tree.app p (fun _ : Fin m => p)).Closed := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ⟨ih,h⟩

private theorem holeAt (j : Fin m) (s : Term n) (h : s.Closed) :
    ∃ (p : Term n) (l : List (Term n)), p.Closed ∧ (∀ a ∈ l, a.Closed) ∧
      ∀ a, applyAll Tree.app s (changeAt j s a) = tail (p ◇ a) l := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨_,[],closedAll h m,by simp,?_⟩
      intro a
      simp [applyAll,changeAt,tail,Fin.succ_ne_zero]
    | succ j =>
      obtain ⟨p,l,c,g,e⟩ := ih j
      refine ⟨p,l ++ [s],c,?_,?_⟩
      · intro a r
        rcases List.mem_append.mp r with k|k
        · exact g a k
        · rwa [List.mem_singleton.mp k]
      intro a
      have last (x : Term n) : tail x (l ++ [s]) = tail x l ◇ s := by
        clear g e
        induction l generalizing x with
        | nil => rfl
        | cons _ _ f => exact f _
      rw [last,← e]
      simp [applyAll, changeAt, (Fin.succ_ne_zero j).symm]
      rfl

theorem erasesOfOmission (j : Fin n) (i : Fin (R.arity j)) (e : Omits i (R.rhs j)) :
    Erases R := by
  let s : Term n := .sym j
  obtain ⟨p,l,c,g,h⟩ := holeAt i s (by trivial)
  refine ⟨p,l,subst (fun _ => s) (R.rhs j),c,g,?_⟩
  intro a _
  rw [← h,← absent e s a]
  exact .single (.fire j _)

theorem omittedArgument (j : Fin n) (i : Fin (R.arity j)) (e : Omits i (R.rhs j))
    (k : Fin n) (h : 2 ≤ R.arity k) : ¬ Uniform R :=
  withBinary (erasesOfOmission j i e) k h

end Presentation
