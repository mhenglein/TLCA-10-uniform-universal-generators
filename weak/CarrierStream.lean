import Splice

/-! A stream of all closed four-letter trees. A Walk is bookkeeping:
    its skip instruction will be implemented by the carrier, not by
    adding a rule to the presentation. -/
namespace Presentation.Choice.Carrier
open WeakCL T Four Machine
open Splice (level leaves inner outer grow)

def cell : E 3 := v 0 ◆ v 2 ◆ v 1
def emit : E 2 := v 0 ◆ .lit (lam cell) ◆ (v 1 ◆ v 1 ◆ (.lit (lam grow) ◆ v 0))
def stream (n : Nat) := lam emit ⬝ lam emit ⬝ level n

inductive Walk : T → T → Prop
  | ski {x y} : Red x y → Walk x y
  | skip (t q) : Walk (lam cell ⬝ t ⬝ q) q
  | trans {x y z} : Walk x y → Walk y z → Walk x z

def Pass (c : T) := ∀ t q, Walk (c ⬝ t ⬝ q) q
def Hits (n : Nat) (t : T) :=
  ∀ c, Pass c → ∀ q, ∃ u, Walk (level n ⬝ c ⬝ q) (c ⬝ t ⬝ u)

variable {n : Nat} {c x y : T}

private theorem rowPass (s : Pass c) (a : T) : Pass (lam inner ⬝ c ⬝ a) :=
  fun t q => (Walk.ski (fire inner (x4 c a t q))).trans (s (a ⬝ t) q)

private theorem rowsPass (ih : ∀ c, Pass c → ∀ q, Walk (level n ⬝ c ⬝ q) q)
    (s : Pass c) : Pass (lam outer ⬝ level n ⬝ c) :=
  fun t q => (Walk.ski (fire outer (x4 (level n) c t q))).trans (ih _ (rowPass s t) q)

theorem passLevel (n : Nat) : ∀ c, Pass c → ∀ q, Walk (level n ⬝ c ⬝ q) q := by
  induction n with
  | zero =>
    intro c s q
    exact (Walk.ski (fire leaves (x2 c q))).trans
      ((s K _).trans ((s S _).trans ((s I _).trans (s Z q))))
  | succ n ih =>
    intro c s q
    exact (Walk.ski (fire grow (x3 (level n) c q))).trans
      ((ih c s _).trans (ih _ (rowsPass ih s) q))

theorem Hits.later {m : Nat} (h : Hits n x) (e : n ≤ m) : Hits m x := by
  induction e with
  | refl => exact h
  | @step j _ ih =>
    intro c s q
    obtain ⟨u,p⟩ := ih c s (level j ⬝ (lam outer ⬝ level j ⬝ c) ⬝ q)
    exact ⟨u,(Walk.ski (fire grow (x3 (level j) c q))).trans p⟩

theorem Hits.app (h : Hits n x) (g : Hits n y) : Hits (n+1) (x ⬝ y) := by
  intro c s q
  obtain ⟨u,p⟩ := h _ (rowsPass (passLevel n) s) q
  obtain ⟨w,r⟩ := g _ (rowPass s x) u
  refine ⟨w,(Walk.ski (fire grow (x3 (level n) c q))).trans ((passLevel n c s _).trans ?_)⟩
  exact p.trans ((Walk.ski (fire outer (x4 (level n) c x u))).trans
    (r.trans (.ski (fire inner (x4 c x y w)))))

theorem hit (t : Term 4) (d : t.Closed) : ∃ n, Hits n (view t) := by
  induction t with
  | param => cases d
  | app _ _ f g =>
    obtain ⟨i,h⟩ := f d.1
    obtain ⟨j,p⟩ := g d.2
    exact ⟨max i j + 1,(h.later (Nat.le_max_left i j)).app (p.later (Nat.le_max_right i j))⟩
  | sym j =>
    refine ⟨0,?_⟩
    intro c s q
    have a := Walk.ski (fire leaves (x2 c q))
    cases j using Fin.cases with
    | zero => exact ⟨_,a⟩
    | succ j =>
      have b := a.trans (s K _)
      cases j using Fin.cases with
      | zero => exact ⟨_,b⟩
      | succ j =>
        have r := b.trans (s S _)
        cases j using Fin.cases with
        | zero => exact ⟨_,r⟩
        | succ j =>
          have e : j = 0 := Subsingleton.elim ..
          cases e
          exact ⟨_,r.trans (s I _)⟩

theorem cover (t : Term 4) (d : t.Closed) :
    ∃ u, Walk (stream 0) (lam cell ⬝ view t ⬝ u) := by
  obtain ⟨n,h⟩ := hit t d
  have stage (i : Nat) : Walk (stream 0) (level i ⬝ lam cell ⬝ stream (i+1)) := by
    have unfold (j : Nat) : Walk (stream j) (level j ⬝ lam cell ⬝ stream (j+1)) :=
      .ski (fire emit (x2 (lam emit) (level j)))
    induction i with
    | zero => exact unfold 0
    | succ i ih => exact ih.trans ((passLevel i _ Walk.skip _).trans (unfold _))
  obtain ⟨u,w⟩ := h _ Walk.skip (stream (n+1))
  exact ⟨u,(stage n).trans w⟩

end Presentation.Choice.Carrier
