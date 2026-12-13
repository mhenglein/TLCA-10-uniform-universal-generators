import Lift

/-!
A term can meet a finite pool in two different ways. Restricting the
term's path bounds its ranks. Restricting the pool's path gives an exit
for a lift. The unrestricted paths can have arbitrarily large budgets.
-/
namespace Interval
open WeakCL T RankProof
variable {b c d i k : Nat} {x y z a a' u v : T} {f : Rank}

def Source (b : Nat) (x : T) :=
  ∃ u ∈ pool b, ∃ v, Route b x v ∧ Red u v

def Exit (b : Nat) (x : T) :=
  ∃ u ∈ pool b, ∃ v, Red x v ∧ Route b u v

theorem routeRed (p : Route b x y) : Red x y := p.bind fun m => m.red

theorem routeApp (p : Route b x y) (q : Route b u v) :
    Route b (x ⬝ u) (y ⬝ v) :=
  (p.map (· ⬝ u) (fun e => .app e .refl)).trans
    (q.map (y ⬝ ·) (fun e => .app .refl e))

theorem poolApp (h : x ∈ pool b) (g : y ∈ pool b) : x ⬝ y ∈ pool (b+1) :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨x,h,List.mem_map.mpr ⟨y,g,rfl⟩⟩))

theorem Source.ofMem (h : x ∈ pool b) : Source b x := ⟨x,h,x,.refl,.refl⟩
theorem Exit.ofMem (h : x ∈ pool b) : Exit b x := ⟨x,h,x,.refl,.refl⟩

theorem Source.mono (h : Source b x) (l : b ≤ c) : Source c x := by
  obtain ⟨u,m,v,p,q⟩ := h
  exact ⟨u,pool_mono l m,v,raiseRoute p l,q⟩

theorem Exit.mono (h : Exit b x) (l : b ≤ c) : Exit c x := by
  obtain ⟨u,m,v,p,q⟩ := h
  exact ⟨u,pool_mono l m,v,p,raiseRoute q l⟩

theorem Exit.pre (h : Exit b y) (r : Red x y) : Exit b x := by
  obtain ⟨u,m,v,p,q⟩ := h
  exact ⟨u,m,v,r.trans p,q⟩

theorem Exit.app (h : Exit b x) (g : Exit b a) : Exit (b+1) (x ⬝ a) := by
  obtain ⟨u,m,v,p,q⟩ := h
  obtain ⟨s,n,t,r,w⟩ := g
  exact ⟨_,poolApp m n,_,p.app r,raiseRoute (routeApp q w) (Nat.le_succ _)⟩

theorem routeStrip (p : Route b x y) (r : Red x z) :
    ∃ w, Red y w ∧ Route b z w := by
  induction p generalizing z with
  | refl => exact ⟨_,r,.refl⟩
  | cons m _ ih =>
    obtain ⟨_,a,d⟩ := m.strip (hereditary b) r
    obtain ⟨_,e,f⟩ := ih a
    exact ⟨_,e,.cons d f⟩

theorem Source.red (h : Source b x) (r : Red x y) : Source b y := by
  obtain ⟨u,m,v,p,q⟩ := h
  obtain ⟨w,e,d⟩ := routeStrip p r
  exact ⟨u,m,w,d,q.trans e⟩

theorem Source.rep (h : Source b x) : Represented (pool b) x := by
  obtain ⟨u,m,v,p,q⟩ := h
  exact ⟨u,m,v,routeRed p,q⟩

theorem sourceBound (f : Rank) (b : Nat) :
    Bdd (fun i => ∃ x, Source b x ∧ f.test i x) := by
  obtain ⟨L,s⟩ := safe f b
  refine ⟨L, ?_⟩
  rintro i ⟨x,⟨u,m,v,p,q⟩,h⟩
  apply Nat.lt_of_not_ge
  intro le
  apply s.low i le (show Small b v from ⟨u,m,q⟩)
  clear q
  induction p with
  | refl => exact h
  | cons d _ ih => exact ih (s.keep i le d h)

/-- A single rank detects failure of all uniform source bounds. -/
def outside : Rank where
  test i t := ¬ Source i t
  finite t := by
    obtain ⟨n,h⟩ := covered t
    exact ⟨n,fun _ p => Nat.lt_of_not_ge fun l => p (.ofMem (pool_mono l h))⟩
  pull _ := fun _ _ r e g => e (g.red r)
  stable b := by
    refine ⟨b,?_⟩
    rintro i le t u d no ⟨s,m,v,p,q⟩
    exact no ⟨s,m,v,.cons (d.mono (increase le)) p,q⟩

theorem rankCriterion (P : T → Prop) :
    (∀ f : Rank, Bdd (fun i => ∃ x, P x ∧ f.test i x)) ↔
    ∃ b, ∀ x, P x → Source b x := by
  constructor
  · intro h
    obtain ⟨b,m⟩ := h outside
    exact ⟨b,fun x hx => Classical.byContradiction fun e =>
      Nat.lt_irrefl b (m b ⟨x,hx,e⟩)⟩
  · rintro ⟨b,h⟩ f
    apply (sourceBound f b).mono
    rintro i ⟨x,hx,t⟩
    exact ⟨x,h x hx,t⟩

theorem liftExit (h : Exit b x) (p : Focus (f.test i) k x)
    (le : cutoff f k b ≤ i) : (lift f k).test i x := by
  obtain ⟨u,m,v,r,q⟩ := h
  exact ⟨b,le,x,v,.refl,r,⟨u,m,q⟩,p⟩

/-- Build a surrounding context from the hole outwards. -/
inductive Layers (b : Nat) : Nat → T → T → Prop
  | done {x : T} : Layers b 0 x x
  | left {d : Nat} {x a y : T} : Exit b a → Layers b d (x ⬝ a) y → Layers b (d+1) x y
  | right {d : Nat} {x a y : T} : Exit b a → Layers b d (a ⬝ x) y → Layers b (d+1) x y

theorem Layers.mono (p : Layers b d x y) (l : b ≤ c) : Layers c d x y := by
  induction p with
  | done => exact .done
  | left e _ ih => exact .left (e.mono l) ih
  | right e _ ih => exact .right (e.mono l) ih

def Observed (b d : Nat) (f : Rank) (k i : Nat) :=
  ∃ x y, Exit b x ∧ Layers b d x y ∧ Source b y ∧ Focus (f.test i) k x

theorem layerBound (b d : Nat) (f : Rank) (k : Nat) : Bdd (Observed b d f k) := by
  induction d generalizing b f k with
  | zero =>
    obtain ⟨n,h⟩ := sourceBound (lift f k) b
    refine ⟨max n (cutoff f k b),?_⟩
    rintro i ⟨x,y,e,p,s,g⟩
    cases p
    exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_left ..) le)
      (h i ⟨_,s,liftExit e g (Nat.le_trans (Nat.le_max_right ..) le)⟩)
  | succ d ih =>
    obtain ⟨m,h⟩ := ih (b+1) f (k+1)
    obtain ⟨n,r⟩ := ih (b+1) (lift f k) 0
    refine ⟨max m (max n (cutoff f k b)),?_⟩
    rintro i ⟨x,y,e,p,s,g⟩
    have l := Nat.le_succ b
    cases p with
    | left a q =>
      have := h i ⟨_,_,e.app a,q.mono l,s.mono l,
        g.imp (fun u => .left u) (fun u => .left u)⟩
      omega
    | right a q =>
      apply Nat.lt_of_not_ge
      intro le
      have := r i ⟨_,_,a.app e,q.mono l,s.mono l,.inr (.here (liftExit e g (by omega)))⟩
      omega

def Admits (b : Nat) : Ctx → Prop
  | .hole => True
  | .left c a | .right a c => Admits b c ∧ Exit b a

theorem Layers.more (q : Layers b d x y) (r : Layers b 1 y z) :
    Layers b (d+1) x z := by
  induction q with
  | done => exact r
  | left e _ ih => exact .left e (ih r)
  | right e _ ih => exact .right e (ih r)

theorem pack {C : Ctx} (p : Admits b C) (x : T) : Layers b C.depth x (C.plug x) := by
  induction C with
  | hole => exact .done
  | left C a ih => exact (ih p.1).more (.left p.2 .done)
  | right a C ih => exact (ih p.1).more (.right p.2 .done)

theorem slotBound (b d k : Nat) :
    ∃ n, ∀ {C : Ctx} {x y a : T}, Admits b C → C.depth ≤ d → Source b x →
      Red x (C.plug y) → Exit b y →
      Focus (fun t => t = a) k y → Source n a := by
  obtain ⟨n,h⟩ := Bdd.list (l := List.range (d+1)) (p := fun j => Observed b j outside k)
    (fun j _ => layerBound b j outside k)
  refine ⟨n,?_⟩
  intro C x y a c l s r e g
  apply Classical.byContradiction
  intro no
  have cast : ∀ t, t = a → outside.test n t := fun _ eq => eq.symm ▸ no
  have pend : ∀ {k y}, Pending (fun t => t = a) k y → Pending (outside.test n) k y := by
    intro j t u
    induction u with
    | here eq => exact .here (cast _ eq)
    | left _ ih => exact .left ih
  have t := g.imp (fun u => u.mono cast) pend
  exact Nat.lt_irrefl n (h n ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le l),
    y,_,e,pack c y,s.red r,t⟩)

end Interval
