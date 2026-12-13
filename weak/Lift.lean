import Detour

namespace RankProof
open WeakCL T

variable {b c k i : Nat} {x y z : T} {f : Rank}

theorem poolBound (f : Rank) (k b : Nat) :
    Bdd (fun i => ∃ t ∈ pool b, Visit f k b i t) :=
  Bdd.list (l := pool b) (p := fun t i => Visit f k b i t) fun t _ => visitBound f k b t

noncomputable def cutoff (f : Rank) (k b : Nat) :=
  Classical.choose (poolBound f k b)

def Lifted (f : Rank) (k i : Nat) (x : T) :=
  ∃ b, cutoff f k b ≤ i ∧ Visit f k b i x

theorem liftedFinite (f : Rank) (k : Nat) (x : T) : Bdd (fun i => Lifted f k i x) := by
  obtain ⟨n,h⟩ := covered x
  have small := Bdd.list (l := List.range n) (p := fun b i => Visit f k b i x)
    fun b _ => visitBound f k b x
  apply small.mono
  rintro i ⟨b,l,v⟩
  refine ⟨b,List.mem_range.mpr (Nat.lt_of_not_ge fun le => ?_),v⟩
  exact Nat.not_lt_of_ge l (Classical.choose_spec (poolBound f k b) i
    ⟨x,pool_mono le h,v⟩)

theorem liftedPull (f : Rank) (k i : Nat) : Pull (Lifted f k i) := by
  rintro t u d ⟨b,l,y,z,p,q,g,h⟩
  exact ⟨b,l,y,z,d.trans p,q,g,h⟩

/-- A cheap development can be pushed through both sides of the visit.
    Raising the budget to max b c introduces only one possible new cutoff. -/
theorem liftedStable (f : Rank) (k c : Nat) :
    ∃ L, ∀ i, L ≤ i → ∀ ⦃x y⦄, Move c x y → Lifted f k i x → Lifted f k i y := by
  obtain ⟨L,s⟩ := safe f c
  refine ⟨max L (cutoff f k c), ?_⟩
  rintro i le x y d ⟨b,lo,v,r,p,q,⟨u,m,w⟩,g⟩
  obtain ⟨v',p',e⟩ := d.strip (hereditary c) p
  obtain ⟨r',q',a⟩ := e.strip (hereditary c) q
  have l : cutoff f k (max b c) ≤ i := by
    rcases Nat.le_total b c with h|h
    · rw [Nat.max_eq_right h]; omega
    · rwa [Nat.max_eq_left h]
  exact ⟨max b c,l,v',r',p',q',
    ⟨u,pool_mono (Nat.le_max_left ..) m,
      (raiseRoute w (Nat.le_max_left ..)).trans
        (.single (a.mono (increase (Nat.le_max_right ..))))⟩,
    focusKeep s (by omega) e g⟩

noncomputable def lift (f : Rank) (k : Nat) : Rank :=
  ⟨Lifted f k,liftedFinite f k,liftedPull f k,liftedStable f k⟩

/-- Every shared exit supplies a fixed budget for testing the next layer. -/
theorem liftAt (g : Focus (f.test i) k x) (p : Red x y) (h : y ∈ pool b)
    (le : cutoff f k b ≤ i) : (lift f k).test i x :=
  ⟨b,le,x,y,.refl,p,⟨y,h,.refl⟩,g⟩

def base : Rank where
  test i t := Red t (payload i)
  finite t := by
    apply Bdd.unique
    intro i j p q
    obtain ⟨_,a,d⟩ := p.join q
    exact payload_inj (((payload_normal i).red a).trans ((payload_normal j).red d).symm)
  pull _ := fun _ _ d e => d.trans e
  stable _ := by
    refine ⟨0, ?_⟩
    intro i _ t u d r
    obtain ⟨_,p,q⟩ := d.red.join r
    rwa [(payload_normal i).red q]

theorem exit (C : Ctx) (i : Nat) : Red (C.plug (marker i)) (C.plug K) :=
  (show Red (marker i) K from .single .k).plug C

theorem observe (C : Ctx) :
    ∃ (f : Rank) (k N : Nat), ∀ i, N ≤ i → Focus (f.test i) k (C.plug (marker i)) := by
  induction C with
  | hole => exact ⟨base,0,0,fun _ _ => .inl (.k (.inr .refl))⟩
  | left C a ih =>
    obtain ⟨f,k,N,h⟩ := ih
    exact ⟨f,k+1,N,fun i l => (h i l).imp (fun p => .left p) (fun p => .left p)⟩
  | right a C ih =>
    obtain ⟨f,k,N,h⟩ := ih
    obtain ⟨b,e⟩ := covered (C.plug K)
    exact ⟨lift f k,0,max N (cutoff f k b),fun i l =>
      .inr (.here (liftAt (h i (by omega)) (exit C i) e (by omega)))⟩

theorem contextRank (C : Ctx) :
    ∃ (f : Rank) (N : Nat), ∀ i, N ≤ i → f.test i (C.plug (marker i)) := by
  obtain ⟨f,k,N,h⟩ := observe C
  obtain ⟨b,e⟩ := covered (C.plug K)
  exact ⟨lift f k,max N (cutoff f k b),fun i l =>
    liftAt (h i (by omega)) (exit C i) e (by omega)⟩

theorem markerBound (X : T) (C : Ctx) :
    ∃ B, ∀ (flag : Bool) (i : Nat), Steps flag X (C.plug (marker i)) → i < B := by
  obtain ⟨f,N,h⟩ := contextRank C
  obtain ⟨M,u⟩ := f.finite X
  refine ⟨max M N,fun flag i d => Nat.lt_of_not_ge fun le => ?_⟩
  have := u i (f.pull i d.full (h i (by omega)))
  omega

theorem noGenerator (flag : Bool) :
    ¬ ∃ (X : T) (C : Ctx), ∀ t : T, t.Closed flag → Steps flag X (C.plug t) := by
  rintro ⟨X,C,g⟩
  obtain ⟨B,h⟩ := markerBound X C
  exact Nat.lt_irrefl B (h flag B (g _ (marker_closed flag B)))

theorem noSK :
    ¬ ∃ (X : T) (C : Ctx), ∀ t : T, t.Closed false → Steps false X (C.plug t) :=
  noGenerator false

theorem noSKI :
    ¬ ∃ (X : T) (C : Ctx), ∀ t : T, t.Closed true → Steps true X (C.plug t) :=
  noGenerator true

#print axioms RankProof.contextRank
#print axioms RankProof.markerBound
#print axioms RankProof.noSK
#print axioms RankProof.noSKI
end RankProof
