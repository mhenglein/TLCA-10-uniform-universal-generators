import SharpStop

/-! Every machine transition consumes a head step before the remainder
    of the previously checked finite simulation. -/
namespace Presentation.Choice.Machine
open WeakCL T Four Sharp
variable {n : Nat} {p : Program n} {i j : Fin n} {l r : Word}

def Progress (x y : T) := ∃ z, Head x z ∧ Red z y

theorem Progress.thenRed {x y z : T} (h : Progress x y) (e : Red y z) : Progress x z := by
  obtain ⟨u,g,r⟩ := h
  exact ⟨_,g,r.trans e⟩

theorem Progress.left {x y : T} (h : Progress x y) (a : T) : Progress (x ⬝ a) (y ⬝ a) := by
  obtain ⟨u,g,r⟩ := h
  exact ⟨_,.left g,r.left a⟩

theorem runnerStep (p : Program n) (i : Fin n) :
    Progress (runner p ⬝ runner p ⬝ tag i) (entry p i ⬝ runner p) := by
  let f : E 1 := bindOne (.lit (feed (entry p)) ◆ v (m := 2) 0)
  let g : E 1 := bindOne (v (m := 2) 1)
  let σ : Fin 1 → T := fun _ => runner p
  have first : Progress (runner p ⬝ runner p)
      (eval (Sum.elim σ Empty.elim) (bindOne (dispatch p))) := by
    let h : E 1 := .lit S ◆ f
    exact ⟨_,Head.s,(fire h σ).app (fire g σ)⟩
  exact (first.left (tag i)).thenRed
    ((beta (dispatch p) (x2 (runner p) (tag i)) Empty.elim).trans
      ((lookup (entry p) i).left _))

theorem fetchStep {c : Cmd n} (e : p i = c) (l r : Word) :
    Progress (state p i l r)
      (eval (Sum.elim (x3 (runner p) (pack l) (pack r)) Empty.elim) (instruction c)) := by
  subst c
  exact (((runnerStep p i).left _).left _).thenRed
    (fire (instruction (p i)) (x3 (runner p) (pack l) (pack r)))

def Halts (p : Program n) (i : Fin n) (l r : Word) := ∃ b, Run p i l r b

theorem proceed (p : Program n) (i : Fin n) (l r : Word) :
    Halts p i l r ∨ ∃ j u v, Progress (state p i l r) (state p j u v) ∧
      (Halts p j u v → Halts p i l r) := by
  cases h : p i with
  | halt b => exact .inl ⟨b,.halt h⟩
  | swap j =>
    exact .inr ⟨j,r,l,fetchStep h l r,fun ⟨b,g⟩ => ⟨b,.swap h g⟩⟩
  | push a j =>
    exact .inr ⟨j,l,a::r,fetchStep h l r,fun ⟨b,g⟩ => ⟨b,.push h g⟩⟩
  | pop j next =>
    cases r with
    | nil =>
      refine .inr ⟨j,l,[],(fetchStep h l []).thenRed ?_,fun ⟨b,g⟩ => ⟨b,.nil h g⟩⟩
      have e := empty_case (lam (onNil j)) (lam (onCons next))
      exact ((e.left (runner p)).left (pack l)).trans (fire (onNil j) (x2 (runner p) (pack l)))
    | cons a r =>
      refine .inr ⟨next a,l,r,(fetchStep h l (a::r)).thenRed ?_,fun ⟨b,g⟩ => ⟨b,.cons h g⟩⟩
      have e := cons_case (lam (onNil j)) (lam (onCons next)) a r
      exact ((e.left (runner p)).left (pack l)).trans
        ((fire (onCons next) (x4 (tag a) (pack r) (runner p) (pack l))).trans
        ((((lookup (targets next) a).right (runner p ⬝ runner p)).left _).left _))

theorem haltOfStop {k} (h : Stop k (state p i l r)) : Halts p i l r := by
  induction k generalizing i l r with
  | zero =>
    rcases proceed p i l r with u | ⟨_,_,_,⟨z,e,_⟩,_⟩
    · exact u
    · exact (h ⟨z,e⟩).elim
  | succ k ih =>
    rcases proceed p i l r with u | ⟨_,_,_,⟨z,e,d⟩,back⟩
    · exact u
    · unfold Stop at h
      rw [tickStop e] at h
      exact back (ih (stopRed h d))

theorem darkOfNoRun (h : ¬ Halts p i l r) : Shield.Dark (state p i l r) := by
  rintro ⟨_,r,t⟩
  obtain ⟨_,s⟩ := stops r t
  exact h (haltOfStop s)

end Presentation.Choice.Machine
