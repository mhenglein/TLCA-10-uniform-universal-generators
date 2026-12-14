import Opaque

/-!
A finite ordinary reduction can lose only finitely many distinct payloads
in any one argument position counted from the right. The same cutoff
works simultaneously for all positions. The final theorem uses a dark
prefix with two fixed trailing arguments. No switches occur in this file.
-/
namespace RightSlot
open WeakCL T

variable {x y z u : T} {k n b : Nat}

/-- There are k arguments to the right of an operand convertible to K^n S. -/
def Seen (x : T) (k n : Nat) : Prop :=
  ∃ y, Red x y ∧ Pending (fun a => Conv a (payload n)) k y

private def Small (b : Nat) (a : T) : Prop :=
  ∀ i, Conv a (payload i) → i < b

private theorem finite (a : T) : Bdd (fun i => Conv a (payload i)) :=
  Bdd.unique fun _ _ p q => payload_unique (p.symm.trans q)

private theorem smallRed (h : Small b x) (r : Red x y) : Small b y :=
  fun i p => h i (r.conv.trans p)

private def Cheap (b : Nat) : Rule → Prop
  | .k a d => Small b a ∧ Small b d
  | .s a d c => Small b a ∧ Small b d ∧ Small b c
  | .i a => Small b a

private theorem stable : Hereditary (Cheap b) := by
  intro r s h e
  cases e with
  | k p q => exact ⟨smallRed h.1 p, smallRed h.2 q⟩
  | s p q v => exact ⟨smallRed h.1 p, smallRed h.2.1 q, smallRed h.2.2 v⟩
  | i p => exact smallRed h p

private theorem cost (e : Step true x y) : ∃ b, Dev (Cheap b) x y := by
  induction e with
  | @k a d =>
    obtain ⟨l,h⟩ := (finite a).union (finite d)
    exact ⟨l,.k ⟨fun i p => h i (.inl p), fun i p => h i (.inr p)⟩⟩
  | @s a d c =>
    obtain ⟨l,h⟩ := (finite a).union ((finite d).union (finite c))
    exact ⟨l,.s ⟨fun i p => h i (.inl p),fun i p => h i (.inr (.inl p)),
      fun i p => h i (.inr (.inr p))⟩⟩
  | @i a _ =>
    obtain ⟨l,h⟩ := finite a
    exact ⟨l,.i h⟩
  | left _ ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨l,.app h .refl⟩
  | right _ ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨l,.app .refl h⟩

private theorem carry (d : Dev (Cheap b) x y) (le : b ≤ n)
    (p : Pending (fun a => Conv a (payload n)) k x) :
    Pending (fun a => Conv a (payload n)) k y := by
  induction d generalizing k with
  | refl => exact p
  | app _ a ih _ =>
    cases p with
    | here e => exact .here (a.red.conv.symm.trans e)
    | left e => exact .left (ih e)
  | k g =>
    have h := p.hit (Hit.k (k := k) (P := fun _ => True) (.inl trivial))
    cases h with
    | k r => exact (Nat.not_lt.mpr le (r.elim (g.1 n) (g.2 n))).elim
    | left e => cases e with | left e => cases e
  | s g =>
    have h := p.hit (Hit.s (k := k) (P := fun _ => True) (.inl trivial))
    cases h with
    | s r => exact (Nat.not_lt.mpr le (r.elim (g.1 n) (Or.elim · (g.2.1 n) (g.2.2 n)))).elim
    | left e => cases e with | left e => cases e with | left e => cases e
  | i g =>
    have h := p.hit (Hit.i (k := k) (P := fun _ => True) trivial)
    cases h with
    | i r => exact (Nat.not_lt.mpr le (g n r)).elim
    | left e => cases e

/-- One bound for all positions and all paths from the original term. -/
theorem persist (r : Red x y) :
    ∃ b, ∀ n, b ≤ n → ∀ k, Seen x k n → Seen y k n := by
  induction r with
  | refl => exact ⟨0,fun _ _ _ h => h⟩
  | cons e _ ih =>
    obtain ⟨l,d⟩ := cost e
    obtain ⟨m,h⟩ := ih
    refine ⟨max l m,?_⟩
    rintro i le j ⟨_,p,v⟩
    obtain ⟨_,q,t⟩ := d.strip stable p
    exact h i (Nat.le_trans (Nat.le_max_right ..) le) j
      ⟨_,q,carry t (Nat.le_trans (Nat.le_max_left ..) le) v⟩

/-- In particular, a dark test followed by F I I prevents unbounded
    observations in the penultimate position, even before the path. -/
theorem darkTail (r : Red x (y ⬝ u ⬝ I ⬝ I)) (d : Shield.Dark y) :
    Bdd (Seen x 1) := by
  obtain ⟨l,h⟩ := persist r
  refine ⟨l,fun i v => Nat.not_le.mp fun le => ?_⟩
  obtain ⟨_,p,g⟩ := h i le 1 v
  obtain ⟨_,_,rfl,q,_⟩ := ((d.app u).app I).split p
  obtain ⟨_,_,rfl,_,s⟩ := (d.app u).split q
  have ni : Normal I := by intro _ e; cases e
  cases ni.red s
  cases g with
  | left a =>
    cases a with
    | here e =>
      have eq := e.normal ni (payload_normal i)
      cases i <;> cases eq

#print axioms RightSlot.persist
#print axioms RightSlot.darkTail

end RightSlot
