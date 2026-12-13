import Factors

/-!
Comparison with Peng, Lemma 8.1 and Theorem 8.2. Reuse the finite
replacement argument on representatives with a different payment rule.
Cheap steps can go in both directions here, so first prove cheap confluence.
-/
namespace Interval
open WeakCL T RankProof

variable {b c : Nat} {x y z u v : T} {B : List T}

theorem commute (m : Move b x y) (r : Route b x z) :
    ∃ v, Route b y v ∧ Move b z v := by
  induction r generalizing y with
  | refl => exact ⟨_,.refl,m⟩
  | cons e _ ih =>
    obtain ⟨_,a,d⟩ := m.diamond (hereditary b) (hereditary b) e
    obtain ⟨_,q,g⟩ := ih d
    exact ⟨_,.cons a q,g⟩

theorem cheapJoin (p : Route b x y) (r : Route b x z) :
    ∃ v, Route b y v ∧ Route b z v := by
  induction p generalizing z with
  | refl => exact ⟨_,r,.refl⟩
  | cons m _ ih =>
    obtain ⟨_,a,d⟩ := commute m r
    obtain ⟨_,q,g⟩ := ih a
    exact ⟨_,q,.cons d g⟩

def Meet (b : Nat) (x y : T) := ∃ z, Route b x z ∧ Route b y z

theorem Meet.mono (h : Meet b x y) (l : b ≤ c) : Meet c x y := by
  obtain ⟨z,p,q⟩ := h
  exact ⟨z,raiseRoute p l,raiseRoute q l⟩

theorem Meet.trans (h : Meet b x y) (g : Meet b y z) : Meet b x z := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,e,f⟩ := g
  obtain ⟨_,r,s⟩ := cheapJoin q e
  exact ⟨_,p.trans r,f.trans s⟩

theorem Meet.app (p : Meet b x y) (q : Meet b u v) : Meet b (x ⬝ u) (y ⬝ v) := by
  obtain ⟨_,e,f⟩ := p
  obtain ⟨_,r,s⟩ := q
  exact ⟨_,routeApp e r,routeApp f s⟩

theorem eventuallyMeet (h : Conv x y) : ∃ b, Meet b x y := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨b,r⟩ := budget p
  obtain ⟨c,s⟩ := budget q
  exact ⟨max b c,_,raiseRoute r (Nat.le_max_left ..),raiseRoute s (Nat.le_max_right ..)⟩

private theorem uniform {α : Type} (l : List α) (P : Nat → α → Prop)
    (mono : ∀ {b c}, b ≤ c → ∀ a, P b a → P c a)
    (each : ∀ a, ∃ b, P b a) : ∃ b, ∀ a ∈ l, P b a := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨m,g⟩ := each a
    obtain ⟨n,h⟩ := ih
    exact ⟨max m n,List.forall_mem_cons.mpr ⟨mono (Nat.le_max_left ..) a g,
      fun t e => mono (Nat.le_max_right ..) t (h t e)⟩⟩

private def pairs (B : List T) := B.flatMap fun a => B.map (app a)

private def Table (B : List T) (b : Nat) (u : T) :=
  u ∈ pool b ∧ ∀ t, Normal t ∨ t ∈ pairs B → Conv t u → Meet b t u

private theorem table (B : List T) : ∃ b, ∀ u ∈ B, Table B b u := by
  apply uniform B (Table B)
  · exact fun l _ g => ⟨pool_mono l g.1,fun t h e => (g.2 t h e).mono l⟩
  intro u
  obtain ⟨i,a⟩ := covered u
  have all : ∃ j, ∀ t, Normal t → Conv t u → Meet j t u := by
    by_cases h : ∃ t, Normal t ∧ Conv t u
    · obtain ⟨t,p,q⟩ := h
      obtain ⟨j,r⟩ := eventuallyMeet q
      exact ⟨j,fun x f g => ((g.trans q.symm).normal f p).symm ▸ r⟩
    exact ⟨0,fun t p q => (h ⟨t,p,q⟩).elim⟩
  obtain ⟨j,h⟩ := all
  have shapes : ∃ k, ∀ t ∈ pairs B, Conv t u → Meet k t u := by
    apply uniform (pairs B) (fun k t => Conv t u → Meet k t u)
    · exact fun l _ g e => (g e).mono l
    intro t
    by_cases e : Conv t u
    · obtain ⟨k,r⟩ := eventuallyMeet e
      exact ⟨k,fun _ => r⟩
    exact ⟨0,fun g => (e g).elim⟩
  obtain ⟨k,g⟩ := shapes
  refine ⟨max i (max j k),pool_mono (by omega) a,?_⟩
  rintro t (f|f) e
  · exact (h _ f e).mono (by omega)
  · exact (g _ f e).mono (by omega)

private theorem replace (h : ∀ u ∈ B, Table B b u) (p : Good B x) (m : u ∈ B)
    (e : Conv x u) : Meet b x u := by
  induction x generalizing u with
  | app x y ih jh =>
    obtain ⟨s,i,g⟩ := p.fn.top
    obtain ⟨t,j,f⟩ := p.arg.top
    have a : s ⬝ t ∈ pairs B :=
      List.mem_flatMap.mpr ⟨s,i,List.mem_map.mpr ⟨t,j,rfl⟩⟩
    exact ((ih p.fn i g).app (jh p.arg j f)).trans
      ((h _ m).2 _ (.inr a) ((g.app f).symm.trans e))
  | _ => exact (h _ m).2 _ (.inl (by intro _ r; cases r)) e

theorem controlled (B : List T) :
    ∃ b, ∀ x, Good B x → Source b x ∧ Exit b x := by
  obtain ⟨b,h⟩ := table B
  refine ⟨b,fun x p => ?_⟩
  obtain ⟨u,m,e⟩ := p.top
  obtain ⟨z,r,s⟩ := replace h p m e
  have j := (h _ m).1
  exact ⟨⟨u,j,z,r,routeRed s⟩,⟨u,j,z,routeRed r,s⟩⟩

theorem controlledFactors (B : List T) (d : Nat) :
    ∃ L : List T, ∀ (flag : Bool) (X : T) (C : Ctx) (A D Z : T),
      Good B X → Ctx.Good B C → C.depth ≤ d → Good B Z →
      Steps flag X (C.plug (A ⬝ D)) → Red (A ⬝ D) Z →
      Represented L A ∧ Represented L D := by
  obtain ⟨b,h⟩ := controlled B
  have adm : ∀ C : Ctx, Ctx.Good B C → Admits b C := by
    intro C g
    induction C with
    | hole => trivial
    | left _ _ ih | right _ _ ih => exact ⟨ih g.1,(h _ g.2).2⟩
  obtain ⟨L,g⟩ := uniformFactors b d
  exact ⟨L,fun _ _ _ _ _ _ a c l z p q =>
    g (adm _ c) l (h _ a).1 p.full ((h _ z).2.pre q)⟩

/-- Recover Peng's marker theorem as a corollary, without importing
    WeakCL.FiniteControl. The extra K represents the common exit. -/
theorem recoverFiniteControl (B : List T) (d : Nat) :
    ∃ N, ∀ (flag : Bool) (M : T) (C : Ctx) (i : Nat),
      Good B M → Ctx.Good B C → C.depth ≤ d →
      Steps flag M (C.plug (marker i)) → i < N := by
  obtain ⟨L,h⟩ := controlledFactors (K :: B) d
  have fin := Bdd.list (l := L) (p := fun t i => Conv (payload i) t)
    (fun _ _ => Bdd.unique fun _ _ e g => payload_unique (e.trans g.symm))
  obtain ⟨N,m⟩ := fin
  have sub : B ⊆ K :: B := fun _ e => List.mem_cons_of_mem _ e
  refine ⟨N,?_⟩
  intro flag M C i g c l p
  exact m i (h flag M C (K ⬝ K) (payload i) K (g.mono sub) (c.mono sub)
    l (Represented.mem (by simp)) p (.single .k)).2

end Interval
