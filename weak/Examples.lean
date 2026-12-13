import Signatures

namespace Presentation.Examples

open WeakCL

/- A single ternary projection P a b c → b. There is no binary primitive.
   The closed expression P P works as K. -/
def middle : Rules 1 where
  arity _ := 3
  rhs _ := .param 1

theorem middleK : HasK middle := by
  refine ⟨.sym 0 ◇ .sym 0,⟨trivial,trivial⟩,fun a b => ?_⟩
  let args : Fin 3 → Term 1 := Fin.cases b (Fin.cases a (fun _ => .sym 0))
  exact .single (.fire (R := middle) 0 args)

theorem noMiddle : ¬ Uniform middle := withK middleK

/- F a b → G (a b), G x → F G G. The unary head drops its
   argument. The other head supplies the arity. Neither can expose
   a free variable at the head, so there is no K realizer. -/
def mutualRules : Rules 2 where
  arity := Fin.cases 2 (fun _ => 1)
  rhs := Fin.cases (.sym 1 ◇ (.param (1 : Fin 2) ◇ .param (0 : Fin 2)))
    (fun _ => .sym 0 ◇ .sym 1 ◇ .sym 1)

theorem noMutual : ¬ Uniform mutualRules :=
  omittedArgument (R := mutualRules) 1 (0 : Fin 1) ⟨⟨trivial,trivial⟩,trivial⟩ 0 (by decide)

def named : Term 2 → Prop
  | .param _ => False
  | .sym _ => True
  | .app f _ => named f

theorem namedStep {p q : Term 2} (e : Step mutualRules p q) : named p → named q := by
  induction e with
  | left _ ih => exact ih
  | right => exact id
  | fire j xs =>
    intro _
    cases j using Fin.cases with
    | zero => trivial
    | succ => trivial

theorem noMutualK : ¬ HasK mutualRules := by
  rintro ⟨p,c,g⟩
  have init : ∀ t : Term 2, t.Closed → named t := by
    intro t h
    induction t with
    | sym => trivial
    | param => cases h
    | app _ _ f _ => exact f h.1
  have keep : ∀ {x y}, Path mutualRules x y → named x → named y := by
    intro x y r
    induction r with
    | refl => exact id
    | cons e _ ih => exact fun h => ih (namedStep e h)
  exact keep (g (.param 0) (.param 1)) (init p c)

/- The restriction on the signature matters. With just D → D D,
   every finite closed application tree is generated, even in [ ] D. -/
def sprout : Rules 1 where
  arity _ := 0
  rhs _ := .sym 0 ◇ .sym 0

def seed : Term 1 := .sym 0

theorem allTrees (t : Term 1) (h : t.Closed) : Path sprout seed t := by
  induction t with
  | param => cases h
  | sym i =>
    have e : i = 0 := Subsingleton.elim ..
    cases e
    exact .refl
  | app p q ih jh =>
    have grow : Step sprout seed (seed ◇ seed) := .fire 0 Fin.elim0
    exact .cons grow (((ih h.1).map (· ◇ seed) (fun e => .left e)).trans
      ((jh h.2).map (p ◇ ·) (fun e => .right e)))

theorem sproutUniform : Uniform sprout :=
  ⟨seed,.app .hole (.fixed seed),.inl trivial,
   fun t h => allTrees (t ◇ seed) ⟨h,trivial⟩⟩

end Presentation.Examples
