import Events
import SharedExecution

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
  obtain ⟨j,l,g,q⟩ := SharedExecution.travel (run x) (fun e => jump e.head) p
  exact ⟨j,l,g,fun i u v => skipLow s (q i u v)⟩

theorem alignment (m : Move b x y) :
    ∃ p, SharedExecution.Alignment (Skip b) (Sync b) (run x) (run y) p :=
  SharedExecution.align (run x) (run y) (fun e => jump e.head) expose (fun e => next e) m

/-- Between successive aligned positions every skipped label is small. -/
theorem alignAll (s : Safe f b L) (m : Move b x y) (k : Nat) :
    ∃ p : Nat → Nat, (∀ i, Sync b (run x (p i)) (run y i)) ∧
      (∀ i, p i < p (i+1)) ∧
      (∀ j, L < word f k x j → ∃ i, p i = j) := by
  obtain ⟨p,d⟩ := alignment m
  exact ⟨p,d.aligned,fun i => d.order i (i+1) (Nat.lt_succ_self _),
    fun j h => d.cover j fun e => Nat.not_lt_of_ge (skipLow s e) h⟩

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
