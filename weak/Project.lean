import Events

namespace RankProof
open WeakCL T
open Classical

variable {n b k L : Nat} {x y z : T} {f : Rank}

-- Stutter after termination. All the extra numerical entries are zero.
noncomputable def tick (x : T) : T :=
  if h : ∃ y, Head x y then choose h else x

theorem tick_eq (e : Head x y) : tick x = y := by
  unfold tick
  rw [dite_eq_left (show ∃ y, Head x y from ⟨y,e⟩)]
  exact Head.det (choose_spec _) e

noncomputable def run (x : T) : Nat → T
  | 0 => x
  | n+1 => tick (run x n)

theorem run_heads (x : T) (n : Nat) : Heads x (run x n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [run]
    by_cases e : ∃ u, Head (run x n) u
    · obtain ⟨u,h⟩ := e
      rw [tick_eq h]
      exact ih.trans (.single h)
    · simpa only [tick, dite_eq_right e] using ih

theorem jump (e : Head (run x n) y) : run x (n+1) = y := tick_eq e

noncomputable def word (f : Rank) (k : Nat) (x : T) : Trace.Word :=
  fun n => value f k (run x n)

theorem next (d : Sync b x y) : Move b (tick x) (tick y) := by
  by_cases ex : ∃ t, Head x t
  · obtain ⟨u,h⟩ := ex
    obtain ⟨v,g,r⟩ := d.head h fun _ _ _ _ p q => .app p q
    rwa [tick_eq h, tick_eq g]
  have ey : ¬ ∃ t, Head y t := by
    rintro ⟨t,h⟩
    obtain ⟨v,g,_⟩ := d.flip.head h fun _ _ _ _ p q => .app p q
    exact ex ⟨v,g⟩
  simp only [tick, dite_eq_right ex, dite_eq_right ey]
  clear ex ey
  induction d with
  | app _ e ih => exact .app ih e
  | _ => exact .refl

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

theorem path (f : Rank) (k : Nat) (r : Red x y) :
    Trace.Path (word f k x) (word f k y) := by
  obtain ⟨b,p⟩ := budget r
  obtain ⟨_,s⟩ := safe f b
  obtain ⟨_,h,_⟩ := pathProj s k p
  exact ⟨_,h⟩

end RankProof
