import ChoiceGroundAction
import MachineChecks

/-! Two strict separations, with two symbols and no missing rows. -/
namespace Presentation.Choice.Examples
open WeakCL Nullary

def A : Term 2 := .sym 0
def B : Term 2 := .sym 1
def symbol (b : Bool) : Term 2 := if b then B else A

def aa : Tree 2 (Fin 0) := .sym 0 ◇ .sym 0
def ab : Tree 2 (Fin 0) := .sym 0 ◇ .sym 1
def ba : Tree 2 (Fin 0) := .sym 1 ◇ .sym 0
def bb : Tree 2 (Fin 0) := .sym 1 ◇ .sym 1

def parity : System 2 := ⟨fun _ => 0, Fin.cases [aa,bb] (fun _ => [ab,ba])⟩
def pairs : System 2 := ⟨fun _ => 0, Fin.cases [aa,ab,ba,bb] (fun _ => [bb])⟩

def bit : Term 2 → Bool
  | .sym j => decide (j = 1)
  | .param _ => false
  | .app l r => xor (bit l) (bit r)

theorem split (x y : Bool) :
    Step parity (symbol (xor x y)) (symbol x ◇ symbol y) := by
  cases x <;> cases y
  · exact .fire (R := parity) 0 Fin.elim0 (r := aa) (.head _)
  · exact .fire (R := parity) 1 Fin.elim0 (r := ab) (.head _)
  · exact .fire (R := parity) 1 Fin.elim0 (r := ba) (.tail _ (.head _))
  · exact .fire (R := parity) 0 Fin.elim0 (r := bb) (.tail _ (.head _))

theorem atom (j : Fin 2) : symbol (bit (.sym j)) = .sym j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have e : i = 0 := Subsingleton.elim ..
    cases e
    rfl

theorem parityTrees (t : Term 2) (c : t.Closed) : Path parity (symbol (bit t)) t := by
  induction t with
  | param => cases c
  | sym j => rw [atom]; exact .refl
  | app _ _ l r => exact .cons (split _ _) (pair (l c.1) (r c.2))

theorem repeatWorks : Uniform parity := by
  refine ⟨A,.app .hole .hole,by exact Nat.zero_lt_succ _,by simp,fun t c => ?_⟩
  have r := parityTrees (t ◇ t) ⟨c,c⟩
  rw [bit] at r
  cases h : bit t <;> rw [h] at r <;> exact r

theorem invariant {x y} (e : Step parity x y) : bit x = bit y := by
  induction e with
  | left _ ih | right _ ih => simp only [bit,ih]
  | @fire j xs r h =>
    cases j using Fin.cases with
    | zero =>
      change r ∈ [aa,bb] at h
      rcases List.mem_cons.mp h with e | e
      · cases e; rfl
      · cases List.mem_singleton.mp e; rfl
    | succ i =>
      have eq : i = 0 := Subsingleton.elim ..
      cases eq
      change r ∈ [ab,ba] at h
      rcases List.mem_cons.mp h with e | e
      · cases e; rfl
      · cases List.mem_singleton.mp e; rfl

private theorem same {x y} (e : Path parity x y) : bit x = bit y := by
  induction e with
  | refl => rfl
  | cons e _ ih => exact (invariant e).trans ih

private theorem distinguish (p : Pattern 2) (h : holes p ≤ 1) :
    bit (p.fill A) = bit (p.fill B) ↔ holes p = 0 := by
  induction p with
  | fixed => exact iff_of_true rfl rfl
  | hole => decide
  | app p q l r =>
    simp only [holes] at h
    have u := l (by omega)
    have v := r (by omega)
    simp only [Pattern.fill,bit,holes]
    have aux : ∀ x y z w : Bool, (x = y ∨ z = w) →
        (xor x z = xor y w ↔ x = y ∧ z = w) := by decide
    rw [aux _ _ _ _ (by rw [u,v]; omega),u,v]
    omega

theorem singleFails : ¬ Single parity := by
  rintro ⟨x,p,_,o,gen⟩
  have e := (same (gen A trivial)).symm.trans (same (gen B trivial))
  have h := o rfl
  have := (distinguish p (by omega)).mp e
  omega

theorem pairsSplit (x y : Bool) : Step pairs A (symbol x ◇ symbol y) := by
  cases x <;> cases y
  · exact .fire (R := pairs) 0 Fin.elim0 (r := aa) (.head _)
  · exact .fire (R := pairs) 0 Fin.elim0 (r := ab) (.tail _ (.head _))
  · exact .fire (R := pairs) 0 Fin.elim0 (r := ba) (.tail _ (.tail _ (.head _)))
  · exact .fire (R := pairs) 0 Fin.elim0 (r := bb) (.tail _ (.tail _ (.tail _ (.head _))))

theorem cover (t : Term 2) (c : t.Closed) : ∃ b, Path pairs (symbol b) t := by
  induction t with
  | param => cases c
  | sym j => exact ⟨bit (.sym j),by rw [atom]; exact .refl⟩
  | app _ _ l r =>
    obtain ⟨i,x⟩ := l c.1
    obtain ⟨j,y⟩ := r c.2
    exact ⟨false,.cons (pairsSplit i j) (pair x y)⟩

theorem singleWorks : Single pairs := by
  refine ⟨A,.app (.fixed A) .hole,Nat.zero_lt_one,fun _ => rfl,fun t c => ?_⟩
  obtain ⟨b,p⟩ := cover t c
  exact .cons (pairsSplit false b) (pair .refl p)

theorem app_target {x y} (e : Step pairs x y) : ∃ a b, y = a ◇ b := by
  cases e with
  | left | right => exact ⟨_,_,rfl⟩
  | @fire j xs r h =>
    cases j using Fin.cases with
    | zero =>
      change r ∈ [aa,ab,ba,bb] at h
      rcases List.mem_cons.mp h with e|h
      · cases e; exact ⟨_,_,rfl⟩
      rcases List.mem_cons.mp h with e|h
      · cases e; exact ⟨_,_,rfl⟩
      rcases List.mem_cons.mp h with e|h
      · cases e; exact ⟨_,_,rfl⟩
      cases List.mem_singleton.mp h
      exact ⟨_,_,rfl⟩
    | succ i =>
      have eq : i = 0 := Subsingleton.elim ..
      cases eq
      change r ∈ [bb] at h
      cases List.mem_singleton.mp h
      exact ⟨_,_,rfl⟩

private theorem isolated {x} {j : Fin 2} (p : Path pairs x (.sym j)) : x = .sym j := by
  cases p with
  | refl => rfl
  | cons e r =>
    obtain ⟨_,_,rfl⟩ := app_target e
    obtain ⟨_,_,eq,_⟩ := splitApp (R := pairs) (fun _ => rfl) r
    cases eq

theorem bareFails : ¬ Bare pairs := by
  rintro ⟨_,_,h⟩
  have e : A = B := (isolated (h A trivial)).symm.trans (isolated (h B trivial))
  exact (by decide : (0 : Fin 2) ≠ 1) (Tree.sym.inj e)

end Presentation.Choice.Examples
