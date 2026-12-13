import Visits

/-! Two opposite head behaviours suffice for an infinite test family.
    The proofs about ordinary SKI use the enlarged relation in one
    direction only. -/

namespace Shield
open WeakCL T
open RankProof (covered)

variable {x y z u v a b h : T} {k i j : Nat}

theorem preserve (r : Reach x y) (l : k ≤ 2) : Tail k x ↔ Tail k y := by
  induction r with
  | refl => rfl
  | cons e _ ih => exact (e.tail l).trans ih

theorem darkIff (r : Reach x y) : Dark x ↔ Dark y := preserve (k := 0) r (by decide)

theorem stableCut (r : Reach x y) (s : Reach a b) : Cut x a ↔ Cut y b :=
  and_congr (preserve r (by decide)) (darkIff s)

/-- A dark prefix cannot become an ordinary head redex. A negative guard
    prevents the new rule as well. -/
theorem stableSplit (d : Dark x) (nc : ¬ Cut x a) (r : Reach (x ⬝ a) y) :
    ∃ u v, y = u ⬝ v ∧ Reach x u ∧ Reach a v := by
  generalize he : x ⬝ a = t at r
  induction r generalizing x a with
  | refl => exact ⟨x,a,he.symm,.refl,.refl⟩
  | cons e _ ih =>
    subst_vars
    cases e with
    | refl => exact ih d nc rfl
    | k => exact False.elim (notK1 d)
    | s => exact False.elim (notS2 d)
    | i => exact False.elim (notI d)
    | drop t => exact (nc t).elim
    | app p q =>
      obtain ⟨_,_,rfl,f,g⟩ := ih ((darkIff p.red).mp d)
        (fun t => nc ((p.cut q).mpr t)) rfl
      exact ⟨_,_,rfl,.cons p f,.cons q g⟩

def Meet (x y : T) := ∃ w, Reach x w ∧ Reach y w

theorem Meet.flip (p : Meet x y) : Meet y x := by
  obtain ⟨_,e,f⟩ := p
  exact ⟨_,f,e⟩

theorem Meet.trans (p : Meet x y) (q : Meet y z) : Meet x z := by
  obtain ⟨_,e,f⟩ := p
  obtain ⟨_,r,s⟩ := q
  obtain ⟨_,a,b⟩ := join f r
  exact ⟨_,e.trans a,s.trans b⟩

theorem Meet.arg (p : Meet (x ⬝ a) (y ⬝ b)) (f : Dark x) (g : Dark y)
    (n : ¬ Cut x a) (m : ¬ Cut y b) : Meet a b := by
  obtain ⟨_,r,s⟩ := p
  obtain ⟨_,_,rfl,_,l⟩ := stableSplit f n r
  obtain ⟨_,_,e,_,t⟩ := stableSplit g m s
  cases e
  exact ⟨_,l,t⟩

def code (u h : T) : Nat → T
  | 0 => u ⬝ h ⬝ u
  | i+1 => code u h i ⬝ h

def anchor (u : T) := u ⬝ u ⬝ u
def mark (u h : T) (i : Nat) := anchor u ⬝ code u h i

theorem codeDark (d : Dark u) (h : T) (i : Nat) : Dark (code u h i) := by
  induction i with
  | zero => exact (d.app h).app u
  | succ _ ih => exact ih.app h

theorem guard (d : Dark u) (h : T) (i : Nat) : Cut (anchor u) (code u h i) :=
  ⟨⟨_,_,.refl,⟨_,_,.refl,d,d⟩,d⟩,codeDark d h i⟩

theorem erase (d : Dark u) (h : T) (i : Nat) : Reach (mark u h i) (anchor u) :=
  .single (.drop (guard d h i) trivial)

private theorem zeroSafe (d : Dark u) (w : ¬ Dark h) : ¬ Cut (u ⬝ h) u := by
  intro p
  obtain ⟨_,_,r,_,q⟩ := p.1.down
  obtain ⟨_,_,e,_,s⟩ := d.split r
  cases e
  exact w (q.pre s)

private theorem clash (d : Dark u) (w : ¬ Dark h) (i : Nat) :
    ¬ Meet (code u h 0) (code u h (i+1)) := by
  intro e
  obtain ⟨_,p,q⟩ := e.arg (d.app h) (codeDark d h i) (zeroSafe d w) (fun t => w t.2)
  exact w ((darkIff q).mpr ((darkIff p).mp d))

theorem separated (d : Dark u) (w : ¬ Dark h)
    (p : Meet (code u h i) (code u h j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ k => exact (clash d w k p).elim
  | succ i ih =>
    cases j with
    | zero => exact (clash d w i p.flip).elim
    | succ j =>
      obtain ⟨_,a,b⟩ := p
      obtain ⟨_,_,rfl,l,_⟩ := stableSplit (codeDark d h i) (fun t => w t.2) a
      obtain ⟨_,_,e,r,_⟩ := stableSplit (codeDark d h j) (fun t => w t.2) b
      cases e
      exact congrArg Nat.succ (ih ⟨_,l,r⟩)

def seedRank (d : Dark u) (w : ¬ Dark h) : Rank where
  test i t := Meet t (code u h i)
  finite _ := Bdd.unique fun _ _ a b => separated d w (a.flip.trans b)
  pull _ := fun _ _ r p => Meet.trans ⟨_,r,.refl⟩ p
  stable _ := ⟨0,fun _ _ _ _ e p => Meet.trans ⟨_,.refl,e.red⟩ p⟩

/-- The focused reduct and the fixed exit can both change when lifting
    through the context. Only the index varies across the family. -/
theorem observe (d : Dark u) (w : ¬ Dark h) (C : Ctx) :
    ∃ (f : Rank) (k N : Nat) (z : T), ∀ i, N ≤ i →
      ∃ y, Reach (C.plug (mark u h i)) y ∧ Reach y z ∧ Focus (f.test i) k y := by
  induction C with
  | hole =>
    exact ⟨seedRank d w,0,0,anchor u,fun i _ =>
      ⟨_,.refl,erase d h i,.inl (.drop (guard d h i) ⟨_,.refl,.refl⟩)⟩⟩
  | left C a ih =>
    obtain ⟨f,k,N,z,g⟩ := ih
    by_cases e : Cut z a
    · refine ⟨f,k,N,z,fun i l => ?_⟩
      obtain ⟨y,r,s,p⟩ := g i l
      have cut : Cut y a := (stableCut s .refl).mpr e
      exact ⟨y,(pair r (.refl (a := a))).trans (.single (.drop cut trivial)),s,p⟩
    · refine ⟨f,k+1,N,z ⬝ a,fun i l => ?_⟩
      obtain ⟨y,r,s,p⟩ := g i l
      have nc : ¬ Cut y a := fun t => e ((stableCut s .refl).mp t)
      exact ⟨_,pair r .refl,pair s .refl,p.imp (.left nc) (.left nc)⟩
  | right a C ih =>
    obtain ⟨f,k,N,z,g⟩ := ih
    obtain ⟨b,m⟩ := covered z
    refine ⟨lift f k,0,max N (cutoff f k b),a ⬝ z,fun i l => ?_⟩
    obtain ⟨y,r,s,p⟩ := g i (by omega)
    exact ⟨_,pair .refl r,pair .refl s,.inr (.here (liftAt p s m (by omega)))⟩

theorem markerBound (d : Dark u) (w : ¬ Dark h) (C : Ctx) (x : T) :
    ∃ N, ∀ i, Reach x (C.plug (mark u h i)) → i < N := by
  obtain ⟨f,k,N,z,g⟩ := observe d w C
  obtain ⟨b,m⟩ := covered z
  obtain ⟨L,r⟩ := (lift f k).finite x
  refine ⟨max N (max L (cutoff f k b)),fun i p => ?_⟩
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨_,a,s,t⟩ := g i (by omega)
  have := r i ((lift f k).pull i (p.trans a) (liftAt t s m (by omega)))
  omega

end Shield
