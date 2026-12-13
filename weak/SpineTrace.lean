import Factors

/-! Read *all* consumed arguments. Keep the full time map, even at
    positions with label zero. Its initial value matters below. -/
namespace Interval.Whole
open WeakCL T RankProof Classical

variable {x y z : T} {b L n i : Nat}

/-- There is no fixed cutoff on the trailing count. -/
def Seen (i : Nat) (x : T) := ∃ k, Hit (outside.test i) k x

theorem finiteSeen (x : T) : Bdd (fun i => Seen i x) := by
  have h : Bdd (fun i => Inside (outside.test i) x) := by
    induction x with
    | app _ _ p q => exact (outside.finite _).union (p.union q)
    | _ => exact outside.finite _
  exact h.mono fun _ p => inside p.choose_spec

noncomputable def cost (x : T) := choose (maximum (finiteSeen x))
noncomputable def events (x : T) : Trace.Word := fun n => cost (run x n)

theorem lower (p : Seen i x) : i < cost x :=
  (choose_spec (maximum (finiteSeen x))).1 i p

theorem high (p : 0 < cost x) : ∃ i, cost x = i+1 ∧ Seen i x :=
  Or.resolve_left (choose_spec (maximum (finiteSeen x))).2 (Nat.ne_of_gt p)

theorem syncCost (s : Safe outside b L) (d : Sync b x y) :
    cost y ≤ cost x ∧ (L < cost x → cost y = cost x) := by
  have le : cost y ≤ cost x := by
    by_cases h : 0 < cost y
    · obtain ⟨i,e,k,t⟩ := high h
      have := lower (x := x) (i := i) ⟨k,d.flip.hit t fun _ _ r => outside.pull i r.red⟩
      omega
    · omega
  refine ⟨le,fun h => ?_⟩
  obtain ⟨i,e,k,t⟩ := high (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  have := lower (x := y) (i := i) ⟨k,d.hit t (s.keep i (by omega))⟩
  omega

/-- The alignment of Project.lean, recording every skipped event. -/
theorem advance (s : Safe outside b L) (m : Move b (run x n) y) :
    ∃ j, n ≤ j ∧ Sync b (run x j) y ∧ ∀ i, n ≤ i → i < j → events x i ≤ L := by
  obtain ⟨t,p,q⟩ := expose m
  clear m
  generalize h : run x n = u at p
  induction p generalizing n with
  | refl => exact ⟨n,Nat.le_refl _,by rwa [h],fun _ l g => (Nat.not_lt_of_ge l g).elim⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨j,l,v,r⟩ := ih q (jump e.head)
    refine ⟨j,by omega,v,fun i a c => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl | u
    · change cost _ ≤ L
      apply Nat.le_of_not_gt
      intro g
      obtain ⟨_,eq,_,t⟩ := high (Nat.lt_of_le_of_lt (Nat.zero_le _) g)
      exact e.low s (by omega) t
    · exact r i u c

def AlignedAt (x y : T) (p : Nat → Nat) :=
  (∀ i j, i < j → p i < p j) ∧ ∀ i, Spine Red (run x (p i)) (run y i)

theorem forget (s : Sync b x y) : Spine Red x y := by
  induction s with
  | app _ a ih => exact .app ih a.red
  | atomK => exact .atomK
  | atomS => exact .atomS
  | atomI => exact .atomI
  | var => exact .var

theorem combine (h : Spine Red x y) (g : Spine Red y z) : Spine Red x z := by
  induction h generalizing z with
  | app _ a ih => cases g with | app e b => exact .app (ih e) (a.trans b)
  | atomK => cases g; exact .atomK
  | atomS => cases g; exact .atomS
  | atomI => cases g; exact .atomI
  | var => cases g; exact .var

structure MapAt (L : Nat) (x y : T) (p : Nat → Nat) : Prop where
  align : AlignedAt x y p
  pull : Trace.Pull (events x) (events y) p
  common : Trace.Match L (events y) (events x) p

theorem move (s : Safe outside b L) (m : Move b x y) : ∃ p, MapAt L x y p := by
  let OK (n i j : Nat) := i ≤ j ∧ Sync b (run x j) (run y n) ∧
    ∀ u, i ≤ u → u < j → events x u ≤ L
  have sel (n i : Nat) : ∃ j, Move b (run x i) (run y n) → OK n i j := by
    by_cases e : Move b (run x i) (run y n)
    · obtain ⟨j,h⟩ := advance s e
      exact ⟨j,fun _ => h⟩
    exact ⟨0,fun r => (e r).elim⟩
  let p : Nat → Nat := Nat.rec (choose (sel 0 0))
    (fun n j => choose (sel (n+1) (j+1)))
  have start : OK 0 0 (p 0) := choose_spec (sel 0 0) m
  have step (i) (e : Sync b (run x (p i)) (run y i)) :
      OK (i+1) (p i+1) (p (i+1)) := choose_spec (sel _ _) (next e)
  have all (i) : Sync b (run x (p i)) (run y i) := by
    induction i with
    | zero => exact start.2.1
    | succ i ih => exact (step i ih).2.1
  have strict (i) : p i < p (i+1) := (step i (all i)).1
  have ord (i j : Nat) (h : i < j) : p i < p j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
      · exact strict _
      · exact Nat.lt_trans (ih e) (strict _)
  have data (i) : events y i ≤ events x (p i) ∧
      (L < events x (p i) → events y i = events x (p i)) := syncCost s (all i)
  have highMap : Trace.Match L (events y) (events x) p := by
    refine ⟨fun i u => ((data i).2 (Nat.lt_of_lt_of_le u (data i).1)).symm,
      fun i j _ _ => ord i j, ?_⟩
    intro j highJ
    have cover (i) (le : j ≤ p i) : ∃ n, p n = j := by
      induction i with
      | zero =>
        rcases Nat.eq_or_lt_of_le le with e|e
        · exact ⟨0,e.symm⟩
        exact (Nat.not_lt_of_ge (start.2.2 j (Nat.zero_le _) e) highJ).elim
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le le with e|e
        · exact ⟨i+1,e.symm⟩
        rcases (show j ≤ p i ∨ p i < j by omega) with l | l
        · exact ih l
        exact (Nat.not_lt_of_ge ((step i (all i)).2.2 j (by omega) e) highJ).elim
    have grows (i) : i ≤ p i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict i))
    obtain ⟨i,rfl⟩ := cover j (grows j)
    exact ⟨i,by rwa [(data i).2 highJ],rfl⟩
  exact ⟨p,⟨ord,fun i => forget (all i)⟩,
    ⟨fun i => (data i).1,fun i j _ _ => ord i j,L,highMap⟩,highMap⟩

theorem route (s : Safe outside b L) (r : Route b x y) : ∃ p, MapAt L x y p := by
  induction r with
  | refl =>
    have h (w : Trace.Word) : Trace.Match L w w id :=
      ⟨fun _ _ => rfl,fun _ _ _ _ e => e,fun i g => ⟨i,g,rfl⟩⟩
    exact ⟨id,⟨fun _ _ e => e,fun _ => forget (same b _)⟩,
      ⟨fun _ => Nat.le_refl _,fun _ _ _ _ e => e,L,h _⟩,h _⟩
  | cons e _ ih =>
    obtain ⟨p,a⟩ := move s e
    obtain ⟨q,d⟩ := ih
    exact ⟨fun i => p (q i),⟨fun i j le => a.align.1 _ _ (d.align.1 i j le),
      fun i => combine (a.align.2 _) (d.align.2 i)⟩,a.pull.comp d.pull,d.common.comp a.common⟩

theorem project (r : Red x y) : ∃ p, AlignedAt x y p ∧ Trace.Pull (events x) (events y) p := by
  obtain ⟨b,d⟩ := budget r
  obtain ⟨_,s⟩ := safe outside b
  obtain ⟨p,g⟩ := route s d
  exact ⟨p,g.align,g.pull⟩

/-- When the labels are unbounded the same upper bound works for the
    initial *time*, including a zero label, of every intermediate run. -/
theorem entry (u : T) (L : Nat) (large : ∀ k, ∃ n, k < events x n) :
    ∃ N, ∀ {y z}, Red x y → Red y z → Trace.Cone L (events u) (events z) →
      ∃ t, t ≤ N ∧ Spine Red (run x t) y := by
  by_cases ex : ∃ w, Red x w ∧ Trace.Cone L (events u) (events w)
  · obtain ⟨_,base,g,cheap⟩ := ex
    obtain ⟨_,_,path⟩ := project base
    obtain ⟨b,highB⟩ := path.high
    obtain ⟨j,rev⟩ := highB.reverse
    let a := max b L
    have link := (rev.up (Nat.le_max_left b L)).comp (cheap.up (Nat.le_max_right ..))
    obtain ⟨n,hn⟩ := large a
    refine ⟨n,?_⟩
    rintro y z s t ⟨_,m⟩
    obtain ⟨p,align,left⟩ := project s
    obtain ⟨q,_,right⟩ := project t
    obtain ⟨inv,r⟩ := m.reverse
    have ref := link.comp (r.up (Nat.le_max_right ..))
    have whole := left.comp right
    obtain ⟨d,top⟩ := whole.high
    have fixed : p (q (inv (g (j n)))) = n := by
      refine Trace.rigid (x := events x) (a := a) (b := max a d)
        (f := fun i => p (q (inv (g (j i))))) ?_ ?_ ?_ ?_ n ?_
      · exact fun i e => Nat.lt_of_lt_of_le (by rwa [ref.eq i e]) (whole.le _)
      · exact fun i j l h lt => whole.order _ _ (by rw [ref.eq i l]; omega)
          (by rw [ref.eq j h]; omega) (ref.order i j l h lt)
      · exact (ref.up (Nat.le_max_left a d)).comp (top.up (Nat.le_max_right ..))
      · exact large
      · exact hn
    refine ⟨p 0,?_,align.2 0⟩
    exact Nat.le_trans (show p 0 ≤ p (q (inv (g (j n)))) from
      (Nat.eq_or_lt_of_le (Nat.zero_le _)).elim (fun h => Nat.le_of_eq (congrArg p h))
        (fun l => Nat.le_of_lt (align.1 _ _ l))) (Nat.le_of_eq fixed)
  · exact ⟨0,fun s t d => (ex ⟨_,s.trans t,d⟩).elim⟩

end Interval.Whole
