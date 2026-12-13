import Align

/-! Apply the filtered head argument of Project, Detour and Lift to
    the extended step and its restricted view of pending arguments. -/
namespace Shield
open WeakCL T Classical
open RankProof (Inside maximum pool pool_mono covered)
variable {b k i j n L : Nat} {x y z u v : T} {f : Rank}
theorem inside (p : Hit (f.test i) k x) : Inside (f.test i) x := by
  have root (z) (h : f.test i z) : Inside (f.test i) z := by
    cases z <;> first | exact h | exact .inl h
  induction p with
  | k p => exact .inr (p.imp (fun h => .inr (.inr (root _ h))) (root _))
  | s p =>
    rcases p with e|e|e
    · exact .inr (.inl (.inr (.inl (.inr (.inr (root _ e))))))
    · exact .inr (.inl (.inr (.inr (root _ e))))
    · exact .inr (.inr (root _ e))
  | i p => exact .inr (.inr (root _ p))
  | drop _ p => exact .inr (.inr (root _ p))
  | left _ _ ih => exact .inr (.inl ih)

theorem boundedHit (f : Rank) (k : Nat) (t : T) : Bdd (fun i => Hit (f.test i) k t) := by
  have h : Bdd (fun i => Inside (f.test i) t) := by
    induction t with
    | app p q a b => exact (f.finite _).union (a.union b)
    | _ => exact f.finite _
  exact h.mono fun _ p => inside p

noncomputable def value (f : Rank) (k : Nat) (t : T) :=
  Classical.choose (maximum (boundedHit f k t))

theorem below (p : Hit (f.test i) k x) : i < value f k x :=
  (Classical.choose_spec (maximum (boundedHit f k x))).1 i p

theorem atValue (p : 0 < value f k x) : ∃ i, value f k x = i+1 ∧ Hit (f.test i) k x :=
  Or.resolve_left (Classical.choose_spec (maximum (boundedHit f k x))).2 (Nat.ne_of_gt p)

theorem skipLow (s : Safe f b L) (d : Skip b x y) : value f k x ≤ L := by
  apply Nat.le_of_not_gt
  intro g
  obtain ⟨i,e,h⟩ := atValue (Nat.lt_of_le_of_lt (Nat.zero_le _) g)
  exact d.low s (by omega) h

theorem syncVal (s : Safe f b L) (d : Sync b x y) :
    value f k y ≤ value f k x ∧ (L < value f k x → value f k y = value f k x) := by
  have le : value f k y ≤ value f k x := by
    by_cases g : 0 < value f k y
    · obtain ⟨i,e,h⟩ := atValue g
      have h' : Hit (f.test i) k x := d.flip.hit h fun _ _ r => f.pull i r.red
      have := below h'
      omega
    · omega
  refine ⟨le,fun g => ?_⟩
  obtain ⟨i,e,h⟩ := atValue (Nat.lt_of_le_of_lt (Nat.zero_le _) g)
  have next := below (d.hit h (s.keep i (by omega)))
  omega

-- Stutter after termination. All the extra numerical entries are zero.
noncomputable def tick (x : T) : T :=
  if h : ∃ y, Turn x y then choose h else x

theorem tick_eq (e : Turn x y) : tick x = y := by
  unfold tick
  rw [dite_eq_left (show ∃ y, Turn x y from ⟨y,e⟩)]
  exact Tick.det (choose_spec _) e

noncomputable def run (x : T) : Nat → T
  | 0 => x
  | n+1 => tick (run x n)

theorem run_heads (x : T) (n : Nat) : Turns x (run x n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [run]
    by_cases e : ∃ u, Turn (run x n) u
    · obtain ⟨u,h⟩ := e
      rw [tick_eq h]
      exact ih.trans (.single h)
    · simpa only [tick, dite_eq_right e] using ih

theorem jump (e : Turn (run x n) y) : run x (n+1) = y := tick_eq e

noncomputable def word (f : Rank) (k : Nat) (x : T) : Trace.Word :=
  fun n => value f k (run x n)

theorem next (d : Sync b x y) : Move b (tick x) (tick y) := by
  by_cases ex : ∃ t, Turn x t
  · obtain ⟨u,h⟩ := ex
    obtain ⟨v,g,r⟩ := d.head h fun _ _ _ _ p q => .app p q
    rwa [tick_eq h, tick_eq g]
  have ey : ¬ ∃ t, Turn y t := by
    rintro ⟨t,h⟩
    obtain ⟨v,g,_⟩ := d.flip.head h fun _ _ _ _ p q => .app p q
    exact ex ⟨v,g⟩
  simp only [tick, dite_eq_right ex, dite_eq_right ey]
  exact related d

theorem travel (s : Safe f b L) (p : Star (Skip b) (run x n) z) :
    ∃ j, n ≤ j ∧ run x j = z ∧ ∀ i, n ≤ i → i < j → word f k x i ≤ L := by
  generalize h : run x n = t at p
  induction p generalizing n with
  | refl => exact ⟨n, Nat.le_refl _, h, fun _ l g => (Nat.not_lt_of_ge l g).elim⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨m,l,g,q⟩ := ih (jump e.head)
    refine ⟨m,by omega,g,fun i a c => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl | u
    · exact skipLow s e
    · exact q i u c

/-- Between successive aligned positions every skipped label is small. -/
theorem alignAll (s : Safe f b L) (m : Move b x y) (k : Nat) :
    ∃ p : Nat → Nat, (∀ i, Sync b (run x (p i)) (run y i)) ∧
      (∀ i, p i < p (i+1)) ∧
      (∀ j, L < word f k x j → ∃ i, p i = j) := by
  let OK (n i j : Nat) := i ≤ j ∧ Sync b (run x j) (run y n) ∧
    ∀ u, i ≤ u → u < j → word f k x u ≤ L
  have sel (n i : Nat) : ∃ j, Move b (run x i) (run y n) → OK n i j := by
    by_cases e : Move b (run x i) (run y n)
    · obtain ⟨t, h, q⟩ := expose e
      obtain ⟨j,g,rfl,u⟩ := travel (k := k) s h
      exact ⟨j,fun _ => ⟨g,q,u⟩⟩
    · exact ⟨0,fun r => (e r).elim⟩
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
  refine ⟨p, all, strict, ?_⟩
  intro j high
  have cover (i) (le : j ≤ p i) : ∃ n, p n = j := by
    induction i with
    | zero =>
      rcases Nat.eq_or_lt_of_le le with e|e
      · exact ⟨0,e.symm⟩
      · exact (Nat.not_lt_of_ge (start.2.2 j (Nat.zero_le _) e) high).elim
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le le with e|e
      · exact ⟨i+1,e.symm⟩
      rcases (show j ≤ p i ∨ p i < j by omega) with h | h
      · exact ih h
      exact (Nat.not_lt_of_ge ((step i (all i)).2.2 j (by omega) e) high).elim
  have grows (i) : i ≤ p i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict i))
  exact cover j (grows j)

theorem projection (s : Safe f b L) (m : Move b x y) (k : Nat) :
    ∃ p, Trace.Pull (word f k x) (word f k y) p ∧ Trace.Match L (word f k y) (word f k x) p := by
  obtain ⟨p, d, strict, cov⟩ := alignAll s m k
  have ord (i j : Nat) (h : i < j) : p i < p j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
      · exact strict _
      · exact Nat.lt_trans (ih e) (strict _)
  have data (i) : word f k y i ≤ word f k x (p i) ∧
      (L < word f k x (p i) → word f k y i = word f k x (p i)) :=
    syncVal s (d i)
  have h : Trace.Match L (word f k y) (word f k x) p := by
    refine ⟨fun i u => ((data i).2 (Nat.lt_of_lt_of_le u (data i).1)).symm,
      fun i j _ _ => ord i j, ?_⟩
    intro j u
    obtain ⟨i,rfl⟩ := cov j u
    exact ⟨i,by rwa [(data i).2 u], rfl⟩
  exact ⟨p, ⟨fun i => (data i).1,fun i j _ _ => ord i j, L,h⟩,h⟩

theorem pathProj (s : Safe f b L) (k : Nat) (r : Route b x y) :
    ∃ p, Trace.Pull (word f k x) (word f k y) p ∧ Trace.Match L (word f k y) (word f k x) p := by
  induction r with
  | refl =>
    have m (w : Trace.Word) : Trace.Match L w w id :=
      ⟨fun _ _ => rfl, fun _ _ _ _ e => e, fun i h => ⟨i,h,rfl⟩⟩
    exact ⟨id,⟨fun _ => Nat.le_refl _,fun _ _ _ _ e => e,L,m _⟩,m _⟩
  | cons d _ ih =>
    obtain ⟨_,p,r⟩ := projection s d k
    obtain ⟨_,q,t⟩ := ih
    exact ⟨_,p.comp q,t.comp r⟩

theorem path (f : Rank) (k : Nat) (r : Reach x y) :
    Trace.Path (word f k x) (word f k y) := by
  obtain ⟨b,p⟩ := budget r
  obtain ⟨_,s⟩ := safe f b
  obtain ⟨_,h,_⟩ := pathProj s k p
  exact ⟨_,h⟩


def Occurs (P : T → Prop) (x : T) := ∃ t, Turns x t ∧ P t

theorem Wait.plain {P : T → Prop} (p : Wait P k x) : Pending P k x := by
  induction p with
  | here q => exact .here q
  | left _ _ ih => exact .left ih

theorem along {P : T → Prop} (r : Turns x y)
    (p : Wait P k x) (a : ¬ Occurs (Hit P k) x) : Wait P k y := by
  induction r with
  | refl => exact p
  | cons e _ ih =>
    exact ih (p.step e (fun h => a ⟨_,.refl,h⟩))
      (fun ⟨_,r,h⟩ => a ⟨_,.cons e r,h⟩)

theorem comparable (p : Turns x y) (q : Turns x z) : Turns y z ∨ Turns z y := by
  induction p generalizing z with
  | refl => exact .inl q
  | cons e r ih =>
    cases q with
    | refl => exact .inr (.cons e r)
    | cons a t => cases e.det a; exact ih t

theorem permanent {P : T → Prop} (p : Occurs (Focus P k) x)
    (h : ¬ Occurs (Hit P k) x) :
    ∃ t, ∀ Q, Occurs (Focus Q k) x → ¬ Occurs (Hit Q k) x → Q t := by
  obtain ⟨u,r,a|a⟩ := p
  · exact (h ⟨_,r,a⟩).elim
  obtain ⟨t,m,w⟩ := a.plain.witness
  refine ⟨t,?_⟩
  rintro Q ⟨v,s,b|b⟩ l
  · exact (l ⟨_,s,b⟩).elim
  have same : ∀ {j : Nat} {x : T} {F : T → Prop}, Wait F j x →
      Pending (fun z => z = t) j x → Wait (fun z => z = t) j x := by
    intro j x F c
    induction c with
    | here => intro e; cases e with | here g => exact .here g
    | left d _ ih => intro e; cases e with | left g => exact .left d (ih g)
  rcases comparable r s with e|e
  · have no : ¬ Occurs (Hit (fun z => z = t) k) u := by
      rintro ⟨_,f,g⟩
      have lift {y : T} {n} (d : Hit (fun z => z = t) n y) : Hit P n y := by
        have back : ∀ {x : T}, x = t → P x := by rintro _ rfl; exact m
        induction d with
        | k p => exact .k (p.imp back back)
        | s p => exact .s (p.imp back
            (Or.imp back back))
        | i e => exact .i (back e)
        | drop p e => exact .drop p (back e)
        | left p _ ih => exact .left p ih
      exact h ⟨_,r.trans f,lift g⟩
    obtain ⟨_,rfl,q⟩ := (along e (same a w) no).plain.same b.plain
    exact q
  · obtain ⟨_,rfl,q⟩ := w.same (along e b (fun ⟨_,f,g⟩ => l ⟨_,s.trans f,g⟩)).plain
    exact q
theorem atTime (p : Turns x y) : ∃ n, run x n = y := by
  suffices ∀ t, Turns t y → ∀ m, run x m = t → ∃ n, run x n = y from this x p 0 rfl
  intro t path
  clear p
  induction path with
  | refl => exact fun m h => ⟨m,h⟩
  | cons e _ ih =>
    intro m h
    rw [← h] at e
    exact ih (m+1) (jump e)

/-- A slot cannot move before the first positive entry. -/
theorem firstHit (p : Focus (f.test i) k x) (h : 0 < word f k x n)
    (first : ∀ j, j < n → word f k x j = 0) : i < word f k x n := by
  have keep (m) (le : m ≤ n) : Focus (f.test i) k (run x m) := by
    induction m with
    | zero => exact p
    | succ m ih =>
      have g := ih (by omega)
      have no : ¬ Hit (f.test i) k (run x m) := by
        intro t
        have lt : i < word f k x m := below t
        rw [first _ le] at lt
        omega
      have pending := Or.resolve_left g no
      by_cases a : ∃ y, Turn (run x m) y
      · obtain ⟨y,e⟩ := a
        rw [jump e]
        exact .inr (pending.step e no)
      · rw [run,tick,dite_eq_right a]
        exact g
  obtain ⟨_,_,hit⟩ := atValue h
  rcases keep n (Nat.le_refl _) with d|d
  · exact below d
  · exact below (d.hit hit)

theorem firstPos {w : Trace.Word} (e : ∃ m, 0 < w m) :
    ∃ n, 0 < w n ∧ ∀ j, j < n → w j = 0 := by
  obtain ⟨m,h⟩ := e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases f : ∃ j, j < m ∧ 0 < w j
    · obtain ⟨j,l,p⟩ := f
      exact ih j l p
    exact ⟨m,h,fun j l => Nat.eq_zero_of_not_pos fun p => f ⟨j,l,p⟩⟩

/-- Pull an observation back along our own alignment, even if the slot
    waits forever. No conversion-class bound on subterms is needed. -/
theorem pullFocus (r : Reach x y) (g : Focus (f.test i) k y) :
    Occurs (Focus (f.test i) k) x := by
  obtain ⟨b,d⟩ := budget r
  obtain ⟨_,s⟩ := safe f b
  suffices ∀ u v, Route b u v → Occurs (Focus (f.test i) k) v →
      Occurs (Focus (f.test i) k) u from this x y d ⟨_,.refl,g⟩
  intro u v p
  induction p with
  | refl => exact id
  | cons m _ ih =>
    intro h
    obtain ⟨_,a,q⟩ := ih h
    obtain ⟨n,rfl⟩ := atTime a
    obtain ⟨_,sync,_,_⟩ := alignAll s m k
    have l := (sync n).flip
    exact ⟨_,run_heads _ _,q.imp (fun t => l.hit t fun _ _ e => f.pull i e.red)
      (fun t => l.pending t fun _ _ e => f.pull i e.red)⟩

/-- If unboundedly many tests reach the observed slot, unboundedly many
    are consumed. Forever-waiting tests all refer to one argument. -/
theorem manyHits (h : Large (fun i => ∃ y, Reach x y ∧ Focus (f.test i) k y)) :
    Large (fun i => Occurs (Hit (f.test i) k) x) := by
  have all : Large (fun i => Occurs (Focus (f.test i) k) x) := by
    apply h.mono
    rintro i ⟨_,p,g⟩
    exact pullFocus p g
  by_cases e : ∃ i, Occurs (Focus (f.test i) k) x ∧ ¬ Occurs (Hit (f.test i) k) x
  · obtain ⟨_,u,v⟩ := e
    obtain ⟨t,st⟩ := permanent u v
    obtain ⟨N,r⟩ := f.finite t
    apply all.tail N
    intro i le g
    exact Classical.byContradiction fun no => Nat.not_lt_of_ge le (r _ (st _ g no))
  exact all.mono fun i p => Classical.byContradiction fun no => e ⟨i,p,no⟩

theorem retained (h : Large (fun i => Occurs (Hit (f.test i) k) x))
    (p : Reach x y) : ∃ j, 0 < word f k y j := by
  obtain ⟨_,d⟩ := path f k p
  obtain ⟨b,r⟩ := d.high
  obtain ⟨i,le,t,e,g⟩ := h b
  obtain ⟨n,rfl⟩ := atTime e
  obtain ⟨j,u,_⟩ := r.onto n (Nat.lt_of_le_of_lt le (below g))
  exact ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) u⟩

def Visit (f : Rank) (k b i : Nat) (x : T) :=
  ∃ y z, Reach x y ∧ Reach y z ∧ (∃ u ∈ pool b, Route b u z) ∧ Focus (f.test i) k y

theorem visitBound (f : Rank) (k b : Nat) (x : T) : Bdd (fun i => Visit f k b i x) := by
  apply Bdd.of_not_large
  intro many
  have hits : Large (fun i => Occurs (Hit (f.test i) k) x) := by
    apply manyHits
    apply many.mono
    rintro i ⟨y,_,p,_,_,g⟩
    exact ⟨y,p,g⟩
  obtain ⟨L,s⟩ := safe f b
  let good (u : T) (i : Nat) :=
    ∃ y z, Reach x y ∧ Reach y z ∧ Route b u z ∧ Focus (f.test i) k y
  have all : Large (fun i => ∃ u ∈ pool b, good u i) := by
    apply many.mono
    rintro i ⟨y,z,p,q,⟨u,m,d⟩,g⟩
    exact ⟨u,m,y,z,p,q,d,g⟩
  obtain ⟨u,_,hu⟩ := Large.pick all
  obtain ⟨B,cap⟩ := Trace.detour (word f k x) (word f k u) L
  obtain ⟨i,le,y,z,p,q,d,g⟩ := hu B
  obtain ⟨_,_,m⟩ := pathProj s k d
  obtain ⟨j,lt,r⟩ := firstPos (retained hits p)
  have bound := cap _ _ (path f k p) (path f k q) ⟨_,m⟩ j r
  exact Nat.not_lt_of_ge (Nat.le_trans bound le) (firstHit g lt r)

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

theorem liftedPull (f : Rank) (k i : Nat) : Back (Lifted f k i) := by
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
theorem liftAt (g : Focus (f.test i) k x) (p : Reach x y) (h : y ∈ pool b)
    (le : cutoff f k b ≤ i) : (lift f k).test i x :=
  ⟨b,le,x,y,.refl,p,⟨y,h,.refl⟩,g⟩

end Shield
