import Machine
import HeadBound

/-! Two public choices. The selector wrappers are part of the actual terms.
    Words are recorded in reverse chronological order. -/
namespace Terminal
open WeakCL T Presentation Presentation.Choice Four
open Machine (E v lam lam_closed fire x2 x3 x4)

/- The arguments are r, f, g, w, q, x, c in this order. -/
def child (j : Fin 7) : E 7 :=
  v 6 ◆ v 6 ◆ v 5 ◆ v 4 ◆ (v j ◆ v 3) ◆ (v 1 ◆ v 2)
def body : E 7 := v 0 ◆ child 5 ◆ child 4
def d := lam body

def resetBody : E 3 := v 0 ◆ (v 2 ◆ v 2) ◆ (v 2 ◆ v 2)
def h := lam resetBody
def reset := h ⬝ h

theorem d_closed : d.Closed true := by
  apply lam_closed
  have c (j) : Machine.pureE (child j) :=
    ⟨⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,trivial,trivial⟩,trivial,trivial⟩
  exact ⟨⟨trivial,c _⟩,c _⟩

theorem reset_closed : reset.Closed true := by
  have f := lam_closed resetBody ⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩
  exact ⟨f,f⟩

/-- A selector need not be a particular bracket abstraction. Its literal
    application must reach the choice offered to each argument. -/
structure Selector (a : T) where
  tree : T
  closed : tree.Closed true
  run : ∀ x, Red (tree ⬝ x) (x ⬝ a ⬝ reset)

def ordinarySelector (a : T) (c : a.Closed true) : Selector a where
  tree := extra (extra I a) reset
  closed := extra_closed (extra_closed rfl c) reset_closed
  run x := (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ x) x from .single (.i rfl)).left _).left _))

structure Plan where
  cmd : Bool → T
  start : T
  zero : T
  cmds : ∀ b, (cmd b).Closed true
  init : start.Closed true
  base : zero.Closed true
  selector : Selector (d ⬝ d ⬝ cmd false ⬝ cmd true ⬝ start ⬝ zero) :=
    ordinarySelector _ ⟨⟨⟨⟨⟨d_closed,d_closed⟩,cmds _⟩,cmds _⟩,init⟩,base⟩

variable (p : Plan)

def stateWord : List Bool → T
  | [] => p.start
  | b :: s => p.cmd b ⬝ stateWord s

theorem state_closed (s : List Bool) : (stateWord p s).Closed true := by
  induction s with
  | nil => exact p.init
  | cons b _ ih => exact ⟨p.cmds b, ih⟩

def Rare := ∀ t, ∃ N, ∀ s, Conv (stateWord p s) t → s.length < N

def ctrl := d ⬝ d ⬝ p.cmd false ⬝ p.cmd true
def stage (s : List Bool) (q : T) := ctrl p ⬝ stateWord p s ⬝ q
def initial := stage p [] p.zero

theorem ctrl_closed : (ctrl p).Closed true := ⟨⟨⟨d_closed,d_closed⟩,p.cmds _⟩,p.cmds _⟩
theorem initial_closed : (initial p).Closed true := ⟨⟨ctrl_closed p,p.init⟩,p.base⟩

def program := p.selector.tree
def first := program p ⬝ K
def second := program p ⬝ (K ⬝ I)
def choices := alternatives (program p)

theorem program_closed : (program p).Closed true := p.selector.closed

theorem first_closed : (first p).Closed true := ⟨program_closed p,trivial⟩
theorem second_closed : (second p).Closed true := ⟨program_closed p,trivial,rfl⟩

theorem select (x : T) : Red (program p ⬝ x) (x ⬝ initial p ⬝ reset) :=
  p.selector.run x

theorem first_run : Red (first p) (initial p) :=
  (select p _).trans (.single .k)

theorem second_run : Red (second p) reset :=
  (select p _).trans (.cons (.left .k) (.single (.i rfl)))

theorem reset_run (x c : T) : Red (reset ⬝ x ⬝ c) (c ⬝ reset ⬝ reset) :=
  fire resetBody (x3 h x c)

def resetOne := S ⬝ (S ⬝ I ⬝ (S ⬝ (K ⬝ h) ⬝ (K ⬝ h))) ⬝ (S ⬝ (K ⬝ h) ⬝ (K ⬝ h))

theorem reset_one (x : T) : Red (reset ⬝ x) resetOne :=
  fire (bindOne resetBody) (x2 h x)

private def args (s : List Bool) (q : T) : Fin 5 → T :=
  Fin.cases q (x4 d (p.cmd false) (p.cmd true) (stateWord p s))

private def args6 (s : List Bool) (q x : T) : Fin 6 → T :=
  Fin.cases x (args p s q)

private def args7 (s : List Bool) (q x c : T) : Fin 7 → T :=
  Fin.cases c (args6 p s q x)

theorem run (s : List Bool) (q x c : T) :
    Red (stage p s q ⬝ x ⬝ c)
      (c ⬝ stage p (false :: s) (x ⬝ q) ⬝ stage p (true :: s) (x ⬝ q)) :=
  fire body (args7 p s q x c)

/-- The last bracket. In each child the state has a fixed protected address. -/
def leftPart :=
  S ⬝ (S ⬝ (S ⬝ (K ⬝ d) ⬝ (K ⬝ d)) ⬝ (K ⬝ p.cmd false)) ⬝ (K ⬝ p.cmd true)
def limb (a b w r : T) := S ⬝ (S ⬝ a ⬝ (S ⬝ b ⬝ (K ⬝ w))) ⬝ r
def arm (s : List Bool) (q x : T) (b : Bool) :=
  limb (leftPart p) (K ⬝ p.cmd b) (stateWord p s) (S ⬝ (K ⬝ x) ⬝ (K ⬝ q))
def crown (u v : T) := S ⬝ (S ⬝ I ⬝ u) ⬝ v

theorem bracket (s : List Bool) (q x : T) :
    Red (stage p s q ⬝ x) (crown (arm p s q x false) (arm p s q x true)) :=
  fire (bindOne body) (args6 p s q x)

theorem arm_run (s : List Bool) (q x c : T) (b : Bool) :
    Red (arm p s q x b ⬝ c) (stage p (b :: s) (x ⬝ q)) := by
  cases b
  · exact beta (child 5) (args7 p s q x c) Empty.elim
  · exact beta (child 4) (args7 p s q x c) Empty.elim

theorem partial_stage (s : List Bool) (q : T) :
    ∃ a b, Red (stage p s q) (S ⬝ a ⬝ b) := by
  let env := Sum.elim (args p s q) (Empty.elim (C := T))
  exact ⟨eval env (bindOne (.lit S ◆ bindOne (v 0 ◆ child 5))),
    eval env (bindOne (bindOne (child 4))),fire (bindOne (bindOne body)) (args p s q)⟩

end Terminal
