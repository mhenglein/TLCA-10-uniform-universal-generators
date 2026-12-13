import BoundsExt

namespace Interval
open WeakCL T RankProof
variable {b c d i k n : Nat} {x y z a u v : T}

/-- An address consisting of k left edges. Its siblings are the last k
    arguments in the input spine, ordered from the outside in. -/
inductive Prefix : Nat → T → T → Prop
  | root {x : T} : Prefix 0 x x
  | more {k : Nat} {x a y : T} : Prefix k x a → Prefix (k+1) (x ⬝ y) a

abbrev Rep (n : Nat) := Represented (pool n)

theorem appRep (p : Rep n x) (q : Rep n y) : Rep (n+1) (x ⬝ y) := by
  obtain ⟨u,m,h⟩ := p
  obtain ⟨v,g,e⟩ := q
  exact ⟨_,poolApp m g,h.app e⟩

theorem up (p : Rep b x) (l : b ≤ n) : Rep n x := p.mono (pool_mono l)

theorem atoms (n : Nat) : Rep n K ∧ Rep n S ∧ Rep n I :=
  ⟨up (.mem (by simp [pool])) (Nat.zero_le n),
   up (.mem (by simp [pool])) (Nat.zero_le n),
   up (.mem (by simp [pool])) (Nat.zero_le n)⟩

theorem smallRep (h : Small b x) : Rep b x := by
  obtain ⟨u,m,r⟩ := h
  exact ⟨u,m,r.conv.symm⟩

/-- All subterms at the end of a cheap path are represented. At S, the
    two new inner applications need one extra level. The root retains
    the old conversion class. -/
theorem poolGood (h : x ∈ pool b) : Good (pool b) x := by
  induction b generalizing x with
  | zero =>
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact Represented.mem (by simp [pool])
  | succ b ih =>
    have top := Represented.mem h
    have l := pool_mono (Nat.le_succ b)
    rcases List.mem_append.mp h with g|g
    · exact (ih g).mono l
    rcases List.mem_cons.mp g with rfl | r
    · exact top
    obtain ⟨p,m,t⟩ := List.mem_flatMap.mp r
    obtain ⟨q,j,rfl⟩ := List.mem_map.mp t
    exact ⟨top,(ih m).mono l,(ih j).mono l⟩

theorem moveGood (p : Move b x y) (g : Good (pool (b+1)) x) :
    Good (pool (b+1)) y := by
  induction p with
  | refl => exact g
  | k => exact g.fn.arg
  | i => exact g.arg
  | @s a c r h =>
    have e : Red (S ⬝ a ⬝ c ⬝ r) (a ⬝ r ⬝ (c ⬝ r)) := .single .s
    exact ⟨g.top.conv e.conv.symm,
      ⟨appRep (smallRep h.1) (smallRep h.2.2),g.fn.fn.arg,g.arg⟩,
      ⟨appRep (smallRep h.2.1) (smallRep h.2.2),g.fn.arg,g.arg⟩⟩
  | app r s f a =>
    exact ⟨g.top.conv (Red.conv (r.red.app s.red)).symm,f g.fn,a g.arg⟩

theorem routeGood (p : Route b x y) (g : Good (pool (b+1)) x) :
    Good (pool (b+1)) y := by
  induction p with
  | refl => exact g
  | cons e _ ih => exact ih (moveGood e g)

theorem Prefix.rep (p : Prefix k x a) (g : Good (pool n) x) : Rep n a := by
  induction p with
  | root => exact g.top
  | more _ ih => exact ih g.fn

def HitsCovered (n k : Nat) (x : T) :=
  ∀ u, Hit (fun t => t = u) k x → Rep n u

/-- One contraction either preserves the cut at k up to reduction or
    consumes that prefix. In the latter case it was a proper prefix of
    one saturated rule. Every argument it had is a hit at this step. -/
theorem transport (p : Prefix k x a) (e : Step true x y) (h : HitsCovered n k x) :
    (∃ u, Prefix k y u ∧ Red a u) ∨ Rep (n+2) a := by
  induction p generalizing y with
  | root => exact .inl ⟨_,.root,.single e⟩
  | @more k x a t p ih =>
    obtain ⟨hk,hs,hi⟩ := atoms n
    cases e with
    | right => exact .inl ⟨_,.more p,.refl⟩
    | left r =>
      rcases ih r (fun u g => h u (.left g)) with ⟨v,j,l⟩|m
      · exact .inl ⟨_,.more j,l⟩
      · exact .inr m
    | k =>
      right
      cases p with
      | root => exact up (appRep hk (h _ (.k (.inl rfl)))) (by omega)
      | more q => cases q with | root => exact up hk (by omega)
    | i =>
      right
      cases p with | root => exact up hi (by omega)
    | s =>
      right
      cases p with
      | root =>
        exact appRep (appRep hs (h _ (.s (.inl rfl))))
          (up (h _ (.s (.inr (.inl rfl)))) (by omega))
      | more q =>
        cases q with
        | root => exact up (appRep hs (h _ (.s (.inl rfl)))) (by omega)
        | more w => cases w with | root => exact up hs (by omega)

theorem prefixAlong (p : Prefix k x a) (r : Red x z)
    (hits : ∀ t, Red x t → Red t z → HitsCovered n k t)
    (g : Good (pool (n+2)) z) : Rep (n+2) a := by
  induction r generalizing a with
  | refl => exact p.rep g
  | cons e q ih =>
    rcases transport p e (hits _ .refl (.cons e q)) with ⟨v,j,l⟩|m
    · exact (ih j (fun t h => hits t (.cons e h)) g).conv l.conv
    · exact m

/-- One finite pool covers every prefix at distance k and every observed
    argument. The source, context, term and local exit can all vary. -/
theorem spineBound (b d k : Nat) :
    ∃ n, ∀ {C : Ctx} {x y : T}, Admits b C → C.depth ≤ d → Source b x →
      Red x (C.plug y) → Exit b y →
      (∀ a, Prefix k y a → Rep n a) ∧
      (∀ a, Focus (fun t => t = a) k y → Source n a) := by
  obtain ⟨m,h⟩ := slotBound b d k
  let n := max b m
  have mb : m ≤ n := Nat.le_max_right ..
  have lb : b ≤ n := Nat.le_max_left ..
  refine ⟨n+2,?_⟩
  intro C x y g l s r e
  refine ⟨?_,fun _ a => (h g l s r e a).mono (by omega)⟩
  intro a p
  obtain ⟨u,j,v,q,w⟩ := e
  have finish := routeGood w ((poolGood j).mono (pool_mono (Nat.le_succ b)))
  refine prefixAlong p q ?_ (finish.mono (pool_mono (by omega)))
  intro t yt tv z hit
  exact ((h g l s (r.trans (yt.plug C)) ⟨u,j,v,tv,w⟩ (.inl hit)).mono mb).rep

theorem uniformFactors (b d : Nat) :
    ∃ L : List T, ∀ {C : Ctx} {x A B : T}, Admits b C → C.depth ≤ d → Source b x →
      Red x (C.plug (A ⬝ B)) → Exit b (A ⬝ B) →
      Represented L A ∧ Represented L B := by
  obtain ⟨m,h⟩ := spineBound b d 1
  obtain ⟨n,g⟩ := slotBound b d 0
  refine ⟨pool (max m n),?_⟩
  intro C x A B c l s r e
  exact ⟨up ((h c l s r e).1 _ (.more .root)) (Nat.le_max_left ..),
    up (g c l s r e (.inr (.here rfl))).rep (Nat.le_max_right ..)⟩

theorem Admits.mono {C : Ctx} (h : Admits b C) (l : b ≤ n) : Admits n C := by
  induction C with
  | hole => trivial
  | left _ _ ih | right _ _ ih => exact ⟨ih h.1,h.2.mono l⟩

theorem admit (C : Ctx) : ∃ b, Admits b C := by
  induction C with
  | hole => exact ⟨0,trivial⟩
  | left C a ih | right a C ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,m⟩ := covered a
    exact ⟨max b c,h.mono (Nat.le_max_left ..),Exit.ofMem (pool_mono (Nat.le_max_right ..) m)⟩

/-- There is no normalization or closedness condition on any term. -/
theorem finiteFactors (X : T) (C : Ctx) (Z : T) :
    ∃ L : List T, ∀ (flag : Bool) (A B : T),
      Steps flag X (C.plug (A ⬝ B)) → Red (A ⬝ B) Z →
      (∃ a ∈ L, Conv A a) ∧ (∃ b ∈ L, Conv B b) := by
  obtain ⟨i,m⟩ := covered X
  obtain ⟨j,g⟩ := admit C
  obtain ⟨k,h⟩ := covered Z
  obtain ⟨L,t⟩ := uniformFactors (max i (max j k)) C.depth
  exact ⟨L,fun _ _ _ r e => t (g.mono (by omega)) (Nat.le_refl _)
    (.ofMem (pool_mono (by omega) m)) r.full (.pre (.ofMem (pool_mono (by omega) h)) e)⟩

end Interval
