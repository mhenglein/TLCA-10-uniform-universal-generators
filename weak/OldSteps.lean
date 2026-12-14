import ReadPath

/-!
# Carrying a restriction through a head computation

A round contracts disjoint redexes satisfying G. The deterministic head
steps need not satisfy G. At a variable head the remaining contractions
are all in individual arguments. Specialize G to the absence of a set of
future names in the redex, allowing those names in its context.
-/
namespace OldSteps
open WeakCL T Reading

variable {x y z t : T} {i : Nat} {F : Nat → Prop} {G : Rule → Prop}

private theorem spineRefl {R : T → T → Prop}
    (refl : ∀ t, R t t) (t : T) : Spine R t t := by
  induction t with
  | app _ _ ih _ => exact .app ih (refl _)
  | _ => constructor

private theorem splitRound {G : Rule → Prop} {x y : T} (p : Dev G x y) :
    Spine (Dev G) x y ∨ ∃ w, Head x w ∧ Dev G w y := by
  induction p with
  | refl => exact .inl (spineRefl (fun _ => .refl) _)
  | app _ e ih _ =>
      rcases ih with h | ⟨_, h, r⟩
      · exact .inl (.app h e)
      · exact .inr ⟨_, .left h, .app r e⟩
  | k _ => exact .inr ⟨_, .k, .refl⟩
  | s _ => exact .inr ⟨_, .s, .refl⟩
  | i _ => exact .inr ⟨_, .i, .refl⟩

theorem project {G : Rule → Prop} {x y u : T} (p : Heads x u)
    (e : Dev G x y) : ∃ w, Heads y w ∧ Dev G u w := by
  induction p generalizing y with
  | refl => exact ⟨_, .refl, e⟩
  | cons h _ ih =>
      rcases splitRound e with s | ⟨_, g, r⟩
      · obtain ⟨_, h', e'⟩ := s.head h (fun _ _ _ _ l r => .app l r)
        obtain ⟨_, p', d'⟩ := ih e'
        exact ⟨_, .cons h' p', d'⟩
      · cases h.det g
        exact ih r

private theorem prepend (e : Spine (Dev G) x y) (p : Spine (Star (Dev G)) y z) :
    Spine (Star (Dev G)) x z := by
  induction e generalizing z with
  | app _ a ih =>
    cases p with
    | app r b => exact .app (ih r) (.cons a b)
  | _ => cases p <;> constructor

/-- No change of the rule predicate is needed, even at a copying step. -/
theorem projectPath (p : Star (Dev G) x y) (h : Heads x t) (v : tip t = .var i) :
    ∃ u, Heads y u ∧ tip u = .var i ∧ Spine (Star (Dev G)) t u := by
  induction p generalizing t with
  | refl => exact ⟨_,h,v,spineRefl (fun _ => .refl) _⟩
  | cons e _ ih =>
    obtain ⟨s,a,d⟩ := project h e
    rcases splitRound d with l | ⟨_,r,_⟩
    · have vs := (sameTip (spineOfIdle (Call.idle ⟨i,v⟩) d.red)).symm.trans v
      obtain ⟨u,b,w,m⟩ := ih a vs
      exact ⟨u,b,w,prepend l m⟩
    · exact (Call.idle ⟨i,v⟩ ⟨_,r⟩).elim

/-- Only the redex itself must be free of the future variables. -/
def OldRule (F : Nat → Prop) (r : Rule) := ∀ i, F i → Avoid i r.lhs

abbrev OldRed (F : Nat → Prop) := Star (Dev (OldRule F))

theorem ordinary (p : OldRed F x y) : Red x y :=
  p.bind (fun r => r.red)

theorem app (p : OldRed F x y) (q : OldRed F z t) :
    OldRed F (x ⬝ z) (y ⬝ t) :=
  (p.map (fun a => a ⬝ z) (fun r => Dev.app r .refl)).trans
    (q.map (fun a => y ⬝ a) (fun r => Dev.app .refl r))

theorem round_avoid (fi : F i) (d : Dev (OldRule F) x y) :
    Avoid i x ↔ Avoid i y := by
  refine ⟨fun h => h.red d.red, ?_⟩
  induction d with
  | refl => exact id
  | app _ _ l r => exact fun h => ⟨l h.1,r h.2⟩
  | k e | s e | i e => exact fun _ => e i fi

theorem future_iff (fi : F i) (p : OldRed F x y) : Avoid i x ↔ Avoid i y := by
  induction p with
  | refl => exact Iff.rfl
  | cons e _ ih => exact (round_avoid fi e).trans ih

/-- The head stays the same. For each operand we obtain both the path
    and preservation of absence for every protected variable. -/
theorem projectOld (p : OldRed F x y) (h : Heads x t) (v : tip t = .var i) :
    ∃ u, Heads y u ∧ tip u = .var i ∧
      Spine (fun a b => OldRed F a b ∧ ∀ j, F j → (Avoid j a ↔ Avoid j b)) t u := by
  obtain ⟨u,a,b,r⟩ := projectPath p h v
  refine ⟨u,a,b,?_⟩
  clear a b v h
  induction r with
  | app _ e ih => exact .app ih ⟨e, fun _ f => future_iff f e⟩
  | _ => constructor

namespace Controls

def future (j : Nat) := j = 9

/-- The step I K → K is old even with the future variable alongside.
    S copies its redex during head reduction. -/
def before : T := S ⬝ .var 0 ⬝ I ⬝ (I ⬝ K) ⬝ .var 9
def after : T := S ⬝ .var 0 ⬝ I ⬝ K ⬝ .var 9
def answer : T := .var 0 ⬝ (I ⬝ K) ⬝ (I ⬝ (I ⬝ K)) ⬝ .var 9

theorem prior : OldRed future before after :=
  .single (.app (.app .refl (.i (fun _ _ => ⟨trivial,trivial⟩))) .refl)

theorem copied :
    ∃ u, Heads after u ∧ tip u = .var 0 ∧
      Spine (fun a b => OldRed future a b ∧
        ∀ j, future j → (Avoid j a ↔ Avoid j b)) answer u :=
  projectOld prior (.single (.left .s)) rfl

def erase : T := .var 0 ⬝ (K ⬝ I ⬝ .var 9)
def erased : T := .var 0 ⬝ I

theorem erasure : Red erase erased := .single (.right .k)

theorem not_old : ¬ OldRed future erase erased := by
  intro p
  have h : Avoid 9 erase := (future_iff (i := 9) (F := future) rfl p).mpr
    ⟨by change 0 ≠ 9; decide, trivial⟩
  exact h.2.2 rfl

end Controls
end OldSteps
