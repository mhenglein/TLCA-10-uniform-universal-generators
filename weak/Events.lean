import Budget

namespace RankProof
open WeakCL T

variable {a b k L i j : Nat} {x y z : T} {f : Rank}

-- A skipped head step is a literal copy of a cheap contraction.
inductive Skip (b : Nat) : T → T → Prop
  | k {p q} : Small b p → Small b q → Skip b (K ⬝ p ⬝ q) p
  | s {p q r} : Small b p → Small b q → Small b r →
      Skip b (S ⬝ p ⬝ q ⬝ r) (p ⬝ r ⬝ (q ⬝ r))
  | i {p} : Small b p → Skip b (I ⬝ p) p
  | left {p q r} : Skip b p q → Skip b (p ⬝ r) (q ⬝ r)

theorem Skip.head (d : Skip b x y) : Head x y := by
  induction d with
  | k => exact .k
  | s => exact .s
  | i => exact .i
  | left _ h => exact .left h

theorem Skip.low (d : Skip b x y) (s : Safe f b L) (h : L ≤ i) :
    ¬ Hit (f.test i) k x := by
  induction d generalizing k with
  | k u v =>
    intro g
    cases g with
    | k p => exact p.elim (s.low i h u) (s.low i h v)
    | left g => cases g with | left g => cases g
  | s u v w =>
    intro g
    cases g with
    | s p => exact p.elim (s.low i h u) (Or.elim · (s.low i h v) (s.low i h w))
    | left g => cases g with | left g => cases g with | left g => cases g
  | i u =>
    intro g
    cases g with
    | i p => exact s.low i h u p
    | left g => cases g
  | left e ih =>
    intro g
    cases g with
    | left g => exact ih g
    | k => cases e with | left e => cases e
    | s => cases e with | left e => cases e with | left e => cases e
    | i => cases e

abbrev Sync (b : Nat) := Spine (Move b)

theorem same (b) (t : T) : Sync b t t := by
  induction t with
  | S => exact .atomS
  | K => exact .atomK
  | I => exact .atomI
  | var => exact .var
  | app _ _ h _ => exact .app h .refl

theorem expose (m : Move b x y) : ∃ t, Star (Skip b) x t ∧ Sync b t y := by
  induction m with
  | refl => exact ⟨_, .refl, same ..⟩
  | app _ n ih _ =>
    obtain ⟨t, p, q⟩ := ih
    exact ⟨_,p.map (· ⬝ _) (fun e => .left e),.app q n⟩
  | k g => exact ⟨_,.single (.k g.1 g.2),same ..⟩
  | s g => exact ⟨_,.single (.s g.1 g.2.1 g.2.2),same ..⟩
  | i g => exact ⟨_,.single (.i g),same ..⟩

theorem focusKeep (s : Safe f b L) (le : L ≤ i) (m : Move b x y)
    (p : Focus (f.test i) k x) : Focus (f.test i) k y := by
  obtain ⟨t, path, sync⟩ := expose m
  have g : Focus (f.test i) k t := by
    clear sync m
    induction path with
    | refl => exact p
    | cons e _ ih =>
      have low := e.low s le (k := k)
      exact ih (.inr ((Or.resolve_left p low).step e.head low))
  exact g.imp (fun h => sync.hit h (s.keep i le)) (fun h => sync.pending h (s.keep i le))

-- Every selected event has finitely many positive tests.
def Inside (P : T → Prop) : T → Prop
  | .app p q => P (.app p q) ∨ Inside P p ∨ Inside P q
  | a => P a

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
  | left _ ih => exact .inr (.inl ih)

theorem boundedHit (f : Rank) (k : Nat) (t : T) : Bdd (fun i => Hit (f.test i) k t) := by
  have h : Bdd (fun i => Inside (f.test i) t) := by
    induction t with
    | app p q a b => exact (f.finite _).union (a.union b)
    | _ => exact f.finite _
  exact h.mono fun _ p => inside p

theorem maximum {P : Nat → Prop} (h : Bdd P) :
    ∃ v, (∀ i, P i → i < v) ∧ (v = 0 ∨ ∃ i, v = i+1 ∧ P i) := by
  obtain ⟨n,hn⟩ := h
  induction n with
  | zero => exact ⟨0,hn,.inl rfl⟩
  | succ n ih =>
    by_cases e : P n
    · exact ⟨_,hn,.inr ⟨n,rfl,e⟩⟩
    · exact ih fun i hi => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hn i hi))
        (fun eq => e (eq ▸ hi))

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

end RankProof
