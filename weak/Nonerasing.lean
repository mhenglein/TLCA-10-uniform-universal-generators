import Shield
import Signatures

/-! Transfer the obstruction back to the presented system. The proof
    relation appears only on the target side of the simulation. -/
namespace Presentation
open WeakCL T
variable {n : Nat} {R : Rules n} {v : T}

private theorem fixedExit (p : Pattern n) {t : Term n} (r : Shield.Reach (translate R t) v) :
    Shield.Reach (translate R (p.fill t)) (p.target R v) := by
  induction p with
  | hole => exact r
  | fixed => exact .refl
  | app _ _ h g => exact Shield.pair h g

private theorem keepOne (R : Rules n) (v : T) {p : Pattern n} (h : p.uses) :
    ∃ C : Ctx, ∀ t, Shield.Reach (translate R t) v →
      Shield.Reach (translate R (p.fill t)) (C.plug (translate R t)) := by
  induction p with
  | hole => exact ⟨.hole,fun _ _ => .refl⟩
  | fixed => cases h
  | app a b f g =>
    rcases h with h|h
    · obtain ⟨c,s⟩ := f h
      exact ⟨.left c (b.target R v),fun t r => Shield.pair (s t r) (fixedExit b r)⟩
    · obtain ⟨c,s⟩ := g h
      exact ⟨.right (a.target R v) c,fun t r => Shield.pair (fixedExit a r) (s t r)⟩

def testArg (u h : Term n) : Nat → Term n
  | 0 => u ◇ h ◇ u
  | i+1 => testArg u h i ◇ h

def specimen (u h : Term n) (i : Nat) := u ◇ u ◇ u ◇ testArg u h i

theorem specimenClosed {u h : Term n} (cu : u.Closed) (ch : h.Closed) (i : Nat) :
    (specimen u h i).Closed := by
  refine ⟨⟨⟨cu,cu⟩,cu⟩,?_⟩
  change (testArg u h i).Closed
  induction i with
  | zero => exact ⟨⟨cu,ch⟩,cu⟩
  | succ _ ih => exact ⟨ih,ch⟩

theorem specimenImage (R : Rules n) (u h : Term n) (i : Nat) :
    translate R (specimen u h i) = Shield.mark (translate R u) (translate R h) i := by
  have eq : translate R (testArg u h i) = Shield.code (translate R u) (translate R h) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun a => a ⬝ translate R h) ih
  exact congrArg (fun a => Shield.anchor (translate R u) ⬝ a) eq

/-- Neither copy counts nor syntactic erasure occur in the hypotheses. -/
theorem mixed {u h : Term n} (cu : u.Closed) (ch : h.Closed) (d : Shield.Dark (translate R u))
    (w : ¬ Shield.Dark (translate R h)) : ¬ Uniform R := by
  rintro ⟨x,p,used,gen⟩
  obtain ⟨C,e⟩ := keepOne R (Shield.anchor (translate R u)) used
  obtain ⟨N,b⟩ := Shield.markerBound d w C (translate R x)
  apply Nat.lt_irrefl N
  apply b
  have exit := Shield.erase d (translate R h) N
  rw [← specimenImage] at exit ⊢
  exact (Shield.ordinary (simulate (gen _ (specimenClosed cu ch N)))).trans (e _ exit)

private theorem unsaturated {α : Type} {m : Nat} (t : Expr (Fin m ⊕ α))
    (ρ : α → T) (pos : 0 < m) : ¬ Shield.Dark (protect m (eval ρ (abstractVec m t))) := by
  match m with
  | 0 => omega
  | 1 =>
    cases t with
    | lit => exact Shield.notK1
    | slot x =>
      cases x with
      | inr => exact Shield.notK1
      | inl j =>
        cases j using Fin.cases with
        | zero => exact Shield.notI
        | succ i => exact Fin.elim0 i
    | app => exact Shield.notS2
  | m+2 =>
    rw [protect,ite_eq_left (show 2 ≤ m+2 by omega)]
    exact Shield.notS2

theorem awakeImage (R : Rules n) (j : Fin n) (pos : 0 < R.arity j) :
    ¬ Shield.Dark (translate R (.sym j)) :=
  fun d => unsaturated (template (R.rhs j)) (env R) pos (d.red (unfoldHead R j))

end Presentation
