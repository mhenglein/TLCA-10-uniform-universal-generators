import WeakCL.Syntax
import Rigidity

/-! A time map depends on the two runs and their steps, before choosing
    labels. Only a literal skip can be omitted. -/
namespace SharedExecution
open WeakCL Classical

variable {α : Type} {skip move sync : α → α → Prop} {x y z : α} {n L : Nat}

/-- Following a finite path of skips records the exact intervening steps. -/
theorem travel (a : Nat → α) (jump : ∀ {i t}, skip (a i) t → a (i+1) = t)
    (r : Star skip (a n) z) :
    ∃ j, n ≤ j ∧ a j = z ∧ ∀ i, n ≤ i → i < j → skip (a i) (a (i+1)) := by
  generalize h : a n = t at r
  induction r generalizing n with
  | refl => exact ⟨n, Nat.le_refl _, h, fun _ l g => (Nat.not_lt_of_ge l g).elim⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨m,l,g,q⟩ := ih (jump e)
    refine ⟨m,Nat.le_of_succ_le l,g,fun i u v => ?_⟩
    rcases Nat.eq_or_lt_of_le u with rfl | lt
    · rwa [jump e]
    · exact q i lt v

structure Alignment (skip sync : α → α → Prop) (a b : Nat → α) (p : Nat → Nat) : Prop where
  aligned : ∀ i, sync (a (p i)) (b i)
  order : ∀ i j, i < j → p i < p j
  cover : ∀ j, ¬ skip (a j) (a (j+1)) → ∃ i, p i = j

/-- Start by exposing a move. After each aligned pair restart one tick
    later on both sides, so even zero-valued positions stay in order. -/
theorem align (a b : Nat → α) (jump : ∀ {i t}, skip (a i) t → a (i+1) = t)
    (expose : ∀ {u v}, move u v → ∃ t, Star skip u t ∧ sync t v)
    (next : ∀ {i j}, sync (a i) (b j) → move (a (i+1)) (b (j+1)))
    (m : move (a 0) (b 0)) : ∃ p, Alignment skip sync a b p := by
  let OK (n i j : Nat) := i ≤ j ∧ sync (a j) (b n) ∧
    ∀ u, i ≤ u → u < j → skip (a u) (a (u+1))
  have sel (n i : Nat) : ∃ j, move (a i) (b n) → OK n i j := by
    by_cases e : move (a i) (b n)
    · obtain ⟨_, h, q⟩ := expose e
      obtain ⟨j,g,rfl,u⟩ := travel a jump h
      exact ⟨j,fun _ => ⟨g,q,u⟩⟩
    exact ⟨0,fun r => (e r).elim⟩
  let p : Nat → Nat := Nat.rec (choose (sel 0 0))
    (fun n j => choose (sel (n+1) (j+1)))
  have start : OK 0 0 (p 0) := choose_spec (sel 0 0) m
  have step (i) (e : sync (a (p i)) (b i)) :
      OK (i+1) (p i+1) (p (i+1)) := choose_spec (sel _ _) (next e)
  have all (i) : sync (a (p i)) (b i) := by
    induction i with
    | zero => exact start.2.1
    | succ i ih => exact (step i ih).2.1
  have strict (i) : p i < p (i+1) := (step i (all i)).1
  refine ⟨p, all, ?_, ?_⟩
  · intro i j h
    induction j with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
      · exact strict _
      · exact Nat.lt_trans (ih e) (strict _)
  intro j keep
  have cover (i) (le : j ≤ p i) : ∃ n, p n = j := by
    induction i with
    | zero =>
      rcases Nat.eq_or_lt_of_le le with e|e
      · exact ⟨0,e.symm⟩
      exact (keep (start.2.2 j (Nat.zero_le _) e)).elim
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le le with e|e
      · exact ⟨i+1,e.symm⟩
      rcases Nat.lt_or_ge (p i) j with h|h
      · exact (keep ((step i (all i)).2.2 j h e)).elim
      exact ih h
  have grows (i) : i ≤ p i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict i))
  exact cover j (grows j)

/-- Only here do we need bounds on labels. A synchronized label may
    decrease, but must stay equal above the source cutoff. -/
theorem Alignment.project {a b : Nat → α} {p : Nat → Nat}
    (d : Alignment skip sync a b p) (label : α → Nat)
    (low : ∀ {u v}, skip u v → label u ≤ L)
    (compare : ∀ {u v}, sync u v → label v ≤ label u ∧ (L < label u → label v = label u)) :
    Trace.Pull (label ∘ a) (label ∘ b) p ∧ Trace.Match L (label ∘ b) (label ∘ a) p := by
  have data (i) := compare (d.aligned i)
  have h : Trace.Match L (label ∘ b) (label ∘ a) p := by
    refine ⟨fun i u => ((data i).2 (Nat.lt_of_lt_of_le u (data i).1)).symm,
      fun i j _ _ => d.order i j, ?_⟩
    intro j high
    obtain ⟨i,rfl⟩ := d.cover j fun e => Nat.not_lt_of_ge (low e) high
    exact ⟨i,Nat.lt_of_lt_of_eq high ((data i).2 high).symm,rfl⟩
  exact ⟨⟨fun i => (data i).1,fun i j _ _ => d.order i j,L,h⟩,h⟩

/-- Compose one time map per move, before selecting an observation k. -/
theorem pathProj (run : α → Nat → α) (label : Nat → α → Nat)
    (step : ∀ {u v}, move u v → ∃ p, Alignment skip sync (run u) (run v) p)
    (low : ∀ {k u v}, skip u v → label k u ≤ L)
    (compare : ∀ {k u v}, sync u v →
      label k v ≤ label k u ∧ (L < label k u → label k v = label k u))
    (r : Star move x y) :
    ∃ p, (∀ i j, i < j → p i < p j) ∧ ∀ k, Trace.Pull (label k ∘ run x) (label k ∘ run y) p ∧
      Trace.Match L (label k ∘ run y) (label k ∘ run x) p := by
  induction r with
  | refl =>
    have m (w : Trace.Word) : Trace.Match L w w id :=
      ⟨fun _ _ => rfl,fun _ _ _ _ e => e,fun i h => ⟨i,h,rfl⟩⟩
    exact ⟨id,fun _ _ e => e,fun _ => ⟨⟨fun _ => Nat.le_refl _,fun _ _ _ _ e => e,L,m _⟩,m _⟩⟩
  | cons e _ ih =>
    obtain ⟨p,d⟩ := step e
    obtain ⟨q,ord,h⟩ := ih
    refine ⟨p ∘ q,fun i j l => d.order _ _ (ord i j l),fun k => ?_⟩
    obtain ⟨left,right⟩ := d.project (label k) low compare
    exact ⟨left.comp (h k).1,(h k).2.comp right⟩

end SharedExecution
