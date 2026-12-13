import Project

namespace RankProof
open WeakCL T

variable {b k i n : Nat} {x y z : T} {f : Rank}

theorem atTime (p : Heads x y) : ∃ n, run x n = y := by
  suffices ∀ t, Heads t y → ∀ m, run x m = t → ∃ n, run x n = y from this x p 0 rfl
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
      by_cases a : ∃ y, Head (run x m) y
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
theorem pullFocus (r : Red x y) (g : Focus (f.test i) k y) :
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
theorem manyHits (h : Large (fun i => ∃ y, Red x y ∧ Focus (f.test i) k y)) :
    Large (fun i => Occurs (Hit (f.test i) k) x) := by
  have all : Large (fun i => Occurs (Focus (f.test i) k) x) := by
    apply h.mono
    rintro i ⟨_,p,g⟩
    exact pullFocus p g
  by_cases e : ∃ i, Occurs (Focus (f.test i) k) x ∧ ¬ Occurs (Hit (f.test i) k) x
  · obtain ⟨_,u,v⟩ := e
    obtain ⟨t,st⟩ := Pending.fixed u v
    obtain ⟨N,r⟩ := f.finite t
    apply all.tail N
    intro i le g
    exact Classical.byContradiction fun no => Nat.not_lt_of_ge le (r _ (st _ g no))
  exact all.mono fun i p => Classical.byContradiction fun no => e ⟨i,p,no⟩

theorem retained (h : Large (fun i => Occurs (Hit (f.test i) k) x))
    (p : Red x y) : ∃ j, 0 < word f k y j := by
  obtain ⟨_,d⟩ := path f k p
  obtain ⟨b,r⟩ := d.high
  obtain ⟨i,le,t,e,g⟩ := h b
  obtain ⟨n,rfl⟩ := atTime e
  obtain ⟨j,u,_⟩ := r.onto n (Nat.lt_of_le_of_lt le (below g))
  exact ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) u⟩

def Visit (f : Rank) (k b i : Nat) (x : T) :=
  ∃ y z, Red x y ∧ Red y z ∧ (∃ u ∈ pool b, Route b u z) ∧ Focus (f.test i) k y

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
    ∃ y z, Red x y ∧ Red y z ∧ Route b u z ∧ Focus (f.test i) k y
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

end RankProof
