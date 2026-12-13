import SpineTrace
import Boundary
import Controlled
import Compiler

/-! A single source budget covers the entire spine in a reduction interval.
    The first part uses all subterms of *head states*. This stronger
    invariant is not claimed for arbitrary reducts. -/
namespace Interval
open WeakCL T RankProof
variable {x y z a t : T} {b n d k : Nat}

theorem Source.app (f : Source b x) (u : Source b y) : Source (b+1) (x ⬝ y) := by
  obtain ⟨_,i,_,p,q⟩ := f
  obtain ⟨_,j,_,r,s⟩ := u
  exact ⟨_,poolApp i j,_,raiseRoute (routeApp p r) (Nat.le_succ _),q.app s⟩

theorem Source.before (p : Route b x y) (l : b ≤ n) (h : Source n y) : Source n x := by
  obtain ⟨u,m,v,q,e⟩ := h
  exact ⟨u,m,v,(raiseRoute p l).trans q,e⟩

/-- Each prefix, including the whole term, and each individual argument. -/
def AllSlots (b : Nat) : T → Prop
  | .app f u => Source b (f ⬝ u) ∧ AllSlots b f ∧ Source b u
  | t => Source b t

theorem AllSlots.top (h : AllSlots b x) : Source b x := by
  cases x with
  | app => exact h.1
  | _ => exact h

theorem AllSlots.mono (h : AllSlots b x) (l : b ≤ n) : AllSlots n x := by
  induction x with
  | app _ _ ih _ => exact ⟨h.1.mono l,ih h.2.1,h.2.2.mono l⟩
  | _ => exact h.top.mono l

theorem AllSlots.part (h : AllSlots b x) (p : Prefix k x y) : Source b y := by
  induction p with
  | root => exact h.top
  | more _ ih => exact ih h.2.1

theorem AllSlots.slot (h : AllSlots b x) (p : Pending (fun t => t = a) k x) :
    Source b a := by
  induction p with
  | here e => exact e ▸ h.2.2
  | left _ ih => exact ih h.2.1

namespace Whole

def Tree (b : Nat) : T → Prop
  | .app f u => Source b (f ⬝ u) ∧ Tree b f ∧ Tree b u
  | t => Source b t

theorem Tree.top (h : Tree b x) : Source b x := by
  cases x with
  | app => exact h.1
  | _ => exact h

theorem Tree.mono (h : Tree b x) (l : b ≤ n) : Tree n x := by
  induction x with
  | app _ _ f u => exact ⟨h.1.mono l,f h.2.1,u h.2.2⟩
  | _ => exact h.top.mono l

theorem finiteTree (x : T) : ∃ b, Tree b x := by
  obtain ⟨b,e⟩ := covered x
  have src := Source.ofMem e
  clear e
  induction x generalizing b with
  | app f u ih ig =>
    obtain ⟨_,i⟩ := covered f
    obtain ⟨_,j⟩ := covered u
    obtain ⟨p,h⟩ := ih _ (Source.ofMem i)
    obtain ⟨q,g⟩ := ig _ (Source.ofMem j)
    exact ⟨max b (max p q),src.mono (by omega),h.mono (by omega),g.mono (by omega)⟩
  | _ => exact ⟨b,src⟩

/-- In the S case only two new proper subterms need a source estimate.
    Reattached ancestors reduce in one step and need no extra budget. -/
theorem preserve (e : Head x y) (g : Tree (n+1) x)
    (low : ¬ Seen n x) : Red x y ∧ Tree (n+1) y := by
  induction e with
  | k => exact ⟨.single .k,g.2.1.2.2⟩
  | i => exact ⟨.single (.i rfl),g.2.2⟩
  | @s u v w =>
    have a : Source n u := Classical.byContradiction fun h => low ⟨0,.s (.inl h)⟩
    have c : Source n v := Classical.byContradiction fun h => low ⟨0,.s (.inr (.inl h))⟩
    have r : Source n w := Classical.byContradiction fun h => low ⟨0,.s (.inr (.inr h))⟩
    exact ⟨.single .s,g.1.red (.single .s),
      ⟨a.app r,g.2.1.2.1.2.2,g.2.2⟩,c.app r,g.2.1.2.2,g.2.2⟩
  | left _ ih =>
    obtain ⟨r,f⟩ := ih g.2.1 (fun ⟨k,p⟩ => low ⟨k+1,.left p⟩)
    exact ⟨r.left _,g.1.red (r.left _),f,g.2.2⟩

theorem boundedRun (cap : ∀ i, events x i ≤ b) : ∃ n, ∀ i, Tree n (run x i) := by
  obtain ⟨m,h⟩ := finiteTree x
  refine ⟨max m b + 1,?_⟩
  intro i
  induction i with
  | zero => exact h.mono (by omega)
  | succ i ih =>
    by_cases f : ∃ y, Head (run x i) y
    · obtain ⟨y,r⟩ := f
      rw [jump r]
      apply (preserve r ih ?_).2
      intro p
      have lt : max m b < events x i := lower p
      exact Nat.not_lt_of_ge (Nat.le_trans (cap i) (Nat.le_max_right ..)) lt
    simpa only [run,tick,dite_eq_right f] using ih

theorem transfer (p : Spine Red x y) (g : Tree n x) : Red x y ∧ AllSlots n y := by
  induction p with
  | app _ r ih =>
    obtain ⟨e,f⟩ := ih g.2.1
    exact ⟨e.app r,g.1.red (e.app r),f,g.2.2.top.red r⟩
  | _ => exact ⟨.refl,g.top⟩

/-- A monotone property has a uniform bound on any finite list of inputs. -/
theorem uniform {α : Type} (l : List α) (P : α → Nat → Prop)
    (up : ∀ a i j, i ≤ j → P a i → P a j) (h : ∀ a, ∃ n, P a n) :
    ∃ n, ∀ a ∈ l, P a n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨i,p⟩ := h a
    obtain ⟨j,q⟩ := ih
    exact ⟨max i j,List.forall_mem_cons.mpr
      ⟨up _ _ _ (Nat.le_max_left ..) p,fun t m => up _ _ _ (Nat.le_max_right ..) (q t m)⟩⟩

theorem through (b : Nat) (x u : T) :
    ∃ n, ∀ {y z}, Red x y → Red y z → Route b u z → AllSlots n y := by
  by_cases large : ∀ k, ∃ i, k < events x i
  · obtain ⟨L,s⟩ := safe outside b
    obtain ⟨N,h⟩ := entry u L large
    obtain ⟨n,f⟩ := uniform (List.range (N+1)) (fun i j => Tree j (run x i))
      (fun _ _ _ l t => t.mono l) (fun i => finiteTree _)
    refine ⟨n,?_⟩
    intro y z p q r
    obtain ⟨_,d⟩ := route s r
    obtain ⟨t,l,a⟩ := h p q ⟨_,d.common⟩
    exact (transfer a (f _ (List.mem_range.mpr (Nat.lt_succ_of_le l)))).2
  · obtain ⟨m,h⟩ := Classical.not_forall.mp large
    obtain ⟨n,f⟩ := boundedRun (b := m) (x := x) fun i => Nat.le_of_not_gt fun l => h ⟨i,l⟩
    refine ⟨n,?_⟩
    intro y z p _ _
    obtain ⟨_,a,_⟩ := project p
    exact (transfer (a.2 0) (f _)).2


theorem small (h : Small b x) : Source b x := by
  obtain ⟨u,m,p⟩ := h
  exact (Source.ofMem m).red p

/-- A cheap contraction can destroy a spine prefix. The lost arguments
    are small and a shorter lost prefix is a partial primitive. -/
theorem back (m : Move b x y) (l : b+2 ≤ n) (h : AllSlots n y) : AllSlots n x := by
  have top : Source n x := Source.before (.single m) (by omega) h.top
  have prim {t} (e : t ∈ pool 0) : Source b t :=
    (Source.ofMem e).mono (Nat.zero_le _)
  induction m with
  | refl => exact h
  | app f a ih _ =>
    exact ⟨top,ih h.2.1 (Source.before (.single f) (by omega) h.2.1.top),
      Source.before (.single a) (by omega) h.2.2⟩
  | k g =>
    have p := prim (t := K) (by simp [pool])
    have u := small g.1
    exact ⟨top,⟨(p.app u).mono (by omega),p.mono (by omega),u.mono (by omega)⟩,
      (small g.2).mono (by omega)⟩
  | s g =>
    have p := prim (t := S) (by simp [pool])
    have u := small g.1
    have v := small g.2.1
    exact ⟨top,⟨((p.app u).app (v.mono (Nat.le_succ b))).mono l,
      ⟨(p.app u).mono (by omega),p.mono (by omega),u.mono (by omega)⟩,
      v.mono (by omega)⟩,(small g.2.2).mono (by omega)⟩
  | i g =>
    have p := prim (t := T.I) (by simp [pool])
    exact ⟨top,p.mono (by omega),(small g).mono (by omega)⟩

theorem root (b : Nat) : ∃ n, ∀ x, Source b x → Exit b x → AllSlots n x := by
  let P (x u : T) (n : Nat) :=
    ∀ y z, Red x y → Red y z → Route b u z → AllSlots n y
  have mono (x u : T) (i j : Nat) (l : i ≤ j) (p : P x u i) : P x u j :=
    fun y z s t v => (p y z s t v).mono l
  obtain ⟨m,g⟩ := uniform (pool b) (fun x i => ∀ u ∈ pool b, P x u i)
    (fun x i j l h u e => mono x u i j l (h u e)) fun x =>
      uniform (pool b) (P x) (mono x) fun u => by
        obtain ⟨n,f⟩ := through b x u
        exact ⟨n,fun _ _ => f⟩
  refine ⟨max m (b+2),?_⟩
  rintro x ⟨v,h,t,left,p⟩ ⟨u,j,r,q,right⟩
  obtain ⟨w,e,f⟩ := routeStrip left q
  have a := (g v h u j t w p e (right.trans f)).mono (Nat.le_max_left m (b+2))
  suffices ∀ {x y}, Route b x y → AllSlots (max m (b+2)) y → AllSlots (max m (b+2)) x
    from this left a
  intro x y path
  induction path with
  | refl => exact id
  | cons d _ ih => exact fun k => back d (Nat.le_max_right ..) (ih k)

/-- Starting with a local exit, the exit of a surrounding application
    combines with its sibling's exit. Use both children on the way back. -/
theorem layer (b d : Nat) :
    ∃ n, ∀ {x y}, Layers b d x y → Source b y → Exit b x → AllSlots n x := by
  induction d generalizing b with
  | zero =>
    obtain ⟨n,g⟩ := root b
    exact ⟨n,fun p => by cases p; exact g _⟩
  | succ d ih =>
    obtain ⟨m,h⟩ := ih (b+1)
    obtain ⟨n,g⟩ := root (max m b)
    refine ⟨max m n,?_⟩
    intro x y p s e
    have l := Nat.le_succ b
    cases p with
    | left a r =>
      have v := h (r.mono l) (s.mono l) (e.app a)
      exact v.2.1.mono (Nat.le_max_left ..)
    | right a r =>
      have v := h (r.mono l) (s.mono l) (a.app e)
      exact (g _ (v.2.2.mono (Nat.le_max_left ..))
        (e.mono (Nat.le_max_right ..))).mono (Nat.le_max_right ..)

end Whole

/-- The budget is chosen before the arity, the term and the position. -/
theorem allSpines (b d : Nat) :
    ∃ n, ∀ {C : Ctx} {x y : T}, Admits b C → C.depth ≤ d → Source b x →
      Red x (C.plug y) → Exit b y → AllSlots n y := by
  obtain ⟨n,h⟩ := Whole.uniform (List.range (d+1))
    (fun i j => ∀ x y, Layers b i x y → Source b y → Exit b x → AllSlots j x)
    (fun _ _ _ l p x y a s e => (p x y a s e).mono l) fun i => by
      obtain ⟨j,h⟩ := Whole.layer b i
      exact ⟨j,fun _ _ => h⟩
  exact ⟨n,fun c l s r e => h _ (List.mem_range.mpr (Nat.lt_succ_of_le l))
    _ _ (pack c _) (s.red r) e⟩

theorem simultaneous (b d : Nat) :
    ∃ n, ∀ {C : Ctx} {x y : T}, Admits b C → C.depth ≤ d → Source b x →
      Red x (C.plug y) → Exit b y → ∀ k a,
      (Prefix k y a ∨ Pending (fun t => t = a) k y) → Source n a := by
  obtain ⟨n,h⟩ := allSpines b d
  refine ⟨n,?_⟩
  intro C x y c l s r e k a p
  exact p.elim (h c l s r e).part (h c l s r e).slot

/-- Keep the class of each function prefix and a budget for each argument. -/
def Profile (b : Nat) : T → Prop
  | .app f u => Rep b (f ⬝ u) ∧ Profile b f ∧ Source b u
  | t => Rep b t

theorem AllSlots.profile (g : AllSlots b x) : Profile b x := by
  induction x with
  | app _ _ ih _ => exact ⟨g.1.rep,ih g.2.1,g.2.2⟩
  | _ => exact g.top.rep

/-- Change arguments independently. Every new prefix is convertible
    to its old counterpart. Only the term side pays for the join. -/
theorem Profile.replace (h : Profile b x) :
    ∃ u z, Good (pool b) u ∧ Route b x z ∧ Red u z := by
  induction x with
  | app f t ih _ =>
    obtain ⟨p,q,g,r,e⟩ := ih h.2.1
    obtain ⟨u,m,v,d,s⟩ := h.2.2
    have path := routeApp r d
    have head := e.app s
    have same := (Red.conv head).trans (routeRed path).conv.symm
    exact ⟨p ⬝ u,q ⬝ v,⟨Represented.conv h.1 same,g,poolGood m⟩,path,head⟩
  | _ => exact ⟨_,_,by assumption,.refl,.refl⟩

theorem profileBound (b : Nat) : ∃ n, ∀ x, Profile b x → Source n x := by
  obtain ⟨m,h⟩ := controlled (pool b)
  refine ⟨max b m,?_⟩
  intro x g
  obtain ⟨u,_,a,p,r⟩ := g.replace
  exact Source.before p (Nat.le_max_left ..) (((h u a).1.red r).mono (Nat.le_max_right ..))

/-- Only the forward direction uses the exit hypothesis. -/
theorem sourceIffProfile (P : T → Prop) (exit : ∀ x, P x → Exit b x) :
    (∃ n, ∀ x, P x → Source n x) ↔ ∃ n, ∀ x, P x → Profile n x := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨n,g⟩ := Whole.root (max b m)
    exact ⟨n,fun x p => (g _ ((h x p).mono (Nat.le_max_right ..))
      ((exit x p).mono (Nat.le_max_left ..))).profile⟩
  · rintro ⟨m,h⟩
    obtain ⟨n,g⟩ := profileBound m
    exact ⟨n,fun x p => g x (h x p)⟩

namespace Whole
open Presentation

def row : Nat → T
  | 0 => T.I
  | n+1 => row n ⬝ T.I

theorem rowExit (n : Nat) : Red (row n) T.I := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (ih.left T.I).trans (.single (.i rfl))

def walk : Expr (Fin 2 ⊕ Empty) :=
  let r := Expr.slot (.inl 1)
  let p := Expr.slot (.inl 0)
  .lit K ◆ (r ◆ r ◆ (p ◆ .lit T.I)) ◆ p

def walker := eval Empty.elim (abstractVec 2 walk)
def start := walker ⬝ walker

theorem unfoldWalk (p : T) : Red (start ⬝ p) (K ⬝ (start ⬝ (p ⬝ T.I)) ⬝ p) :=
  betaVec walk (fun i => Fin.cases (motive := fun _ => T) p (fun _ => walker) i) Empty.elim

/-- One fixed ordinary source and one fixed context contain spines
    of arbitrarily large arity, each reducing to I. -/
theorem longSpines (n : Nat) :
    Red (start ⬝ T.I) (K ⬝ (start ⬝ T.I) ⬝ row n) ∧
    Prefix n (row n) T.I ∧ Red (row n) T.I := by
  have path : Red (start ⬝ T.I) (start ⬝ row n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.trans ((unfoldWalk _).trans (.single .k))
  refine ⟨(path.trans (unfoldWalk _)).trans
    ((((rowExit (n+1)).right start).right K).left _),?_,rowExit n⟩
  clear path
  induction n with
  | zero => exact .root
  | succ _ ih => exact .more ih

/-- A common exit at the root does not give a bound inside arguments. -/
theorem nested :
    (∀ i, Red (K ⬝ K ⬝ (M ⬝ S)) (K ⬝ K ⬝ (M ⬝ payload i)) ∧
      Red (K ⬝ K ⬝ (M ⬝ payload i)) K) ∧
    ¬ ∃ n, ∀ i, Source n (payload i) := by
  refine ⟨fun i => ⟨(global_family i).full,(global_exit i).full⟩,?_⟩
  rintro ⟨n,g⟩
  exact no_finite_payload_cover ⟨pool n,fun i => (g i).rep⟩

end Whole
end Interval
