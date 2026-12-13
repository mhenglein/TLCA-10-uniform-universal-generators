import SpliceStrict
import Sharp

/-! One ordinary source can cover all alternatives except dark ones. -/
namespace Inert.Mixed
open WeakCL T Shield
variable {ds blocks : List T} {a x y z : T}

def erase (a : T) : T → T
  | .var 0 => a
  | .app f t => erase a f ⬝ erase a t
  | t => t

private theorem fixed (a : T) (c : x.Closed true) : erase a x = x := by
  induction x with
  | app _ _ l r => rw [erase,l c.1,r c.2]
  | var => cases c
  | _ => rfl

private theorem mapRed (a : T) (r : Red x y) : Red (erase a x) (erase a y) := by
  apply r.map
  intro f t e
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

structure Covers (ds blocks : List T) (a : T) : Prop where
  safe : Safe blocks
  pure : ∀ d ∈ ds, d.Closed true
  covers : ∀ d ∈ ds, Red a d ∨ d ∈ blocks

private theorem ordinaryStep (s : Safe blocks) (a : T) (e : Step blocks x y)
    (p : Paint blocks x z) : ∃ u, Red (erase a z) (erase a u) ∧ Paint blocks y u := by
  obtain ⟨u,r,g⟩ := advance s e p
  exact ⟨_,mapRed _ r,g⟩

private theorem internal {d : T} (a : T) (m : d ∈ blocks) (r : Red d x)
    (c : x.Closed true) (h : Dark x) (e : Step ds x y) :
    ∃ u, Red (erase a (.var 0)) (erase a u) ∧ Paint blocks y u := by
  obtain ⟨s,f⟩ := pureStep e c
  exact ⟨_,.refl,.block m (r.trans (.single s)) f (h.red (.single s))⟩

private theorem simulate (h : Covers ds blocks a) (e : Step ds x y) (p : Paint blocks x z) :
    ∃ u, Red (erase a z) (erase a u) ∧ Paint blocks y u := by
  induction e generalizing z with
  | k => exact ordinaryStep h.safe a .k p
  | s => exact ordinaryStep h.safe a .s p
  | i => exact ordinaryStep h.safe a .i p
  | @pick d m =>
    cases p with
    | block _ _ c _ => cases c
    | var =>
      rcases h.covers d m with g|g
      · refine ⟨d,?_,plain _ _⟩
        rw [fixed a (h.pure d m)]
        exact g
      · exact ⟨_,.refl,.block g .refl (h.safe d g).1 (h.safe d g).2⟩
  | left e ih =>
    cases p with
    | block m r c f => exact internal a m r c f (.left e)
    | app l r =>
      obtain ⟨u,g,v⟩ := ih l
      refine ⟨_,?_,.app v r⟩
      exact g.left _
  | right e ih =>
    cases p with
    | block m r c f => exact internal a m r c f (.right e)
    | app l r =>
      obtain ⟨u,g,v⟩ := ih r
      refine ⟨_,?_,.app l v⟩
      exact g.right _

theorem projection (h : Covers ds blocks a) (p : Path ds x y) (g : Paint blocks x z) :
    ∃ u, Red (erase a z) (erase a u) ∧ Paint blocks y u := by
  induction p generalizing z with
  | refl => exact ⟨_,.refl,g⟩
  | cons e _ ih =>
    obtain ⟨_,r,f⟩ := simulate h e g
    obtain ⟨_,t,d⟩ := ih f
    exact ⟨_,r.trans t,d⟩

def route (a : T) : Ctx → Ctx
  | .hole => .hole
  | .left C b => .left (route a C) (erase a b)
  | .right b C => .right (erase a b) (route a C)

theorem track (a : T) (C : Ctx) (i : Nat) :
    erase a (C.plug (marker i)) = (route a C).plug (marker i) := by
  induction C with
  | hole => exact fixed _ (marker_closed true i)
  | left _ b h => exact congrArg (· ⬝ erase a b) h
  | right b _ h => exact congrArg (erase a b ⬝ ·) h

theorem bounded (h : Covers ds blocks a) (x : T) : Bounded (Path ds x) := by
  have b : Bounded (fun y => Red (erase a x) (erase a y)) := by
    intro C
    apply (skiBound (erase a x) (route a C)).mono
    intro i p
    exact (track a C i) ▸ (show Red (erase a x) (erase a (C.plug (marker i))) from p)
  intro C
  apply (through blocks b C).mono
  intro i r
  obtain ⟨_,f,g⟩ := projection h r (plain blocks x)
  exact ⟨_,g,f⟩

end Inert.Mixed

namespace Presentation.Choice.Mixed
open WeakCL T Four Shield Machine Splice Splice.Strict
variable {ds blocks : List T} {a x m : T}

theorem impossible (h : Inert.Mixed.Covers ds blocks a) (s : Bool) : ¬ Admits (table ds) s := by
  rintro ⟨x,p,u,_,g⟩
  obtain ⟨C,v⟩ := oneMarker ds p ((uses p).mpr u)
  obtain ⟨N,b⟩ := Inert.Mixed.bounded h (view x) C
  have r := viewPath h.pure (g _ (put_closed (marker N)))
  exact Nat.lt_irrefl N (b N (r.trans (v N)))

theorem reject (c : m.Closed true) (d : Dark (m ⬝ (K ⬝ I))) (s : Bool) :
    ¬ Admits (gate m) s := by
  apply impossible (a := m ⬝ K) (blocks := [m ⬝ (K ⬝ I)])
  constructor
  · intro t h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨c,trivial,rfl⟩,d⟩
  · intro t h
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨c,trivial⟩
    · exact ⟨c,trivial,rfl⟩
  · intro t h
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inl .refl
    · exact .inr (.head _)

/-- Attach a potentially divergent computation only to the losing branch. -/
def wrap (x : T) := extra (extra I I) (x ⬝ (K ⬝ loop))

theorem closed (c : x.Closed true) : (wrap x).Closed true :=
  extra_closed (extra_closed rfl rfl) ⟨c,trivial,loop_closed⟩

theorem idle (x : T) : Idle (wrap x) := by
  rintro ⟨_,h⟩
  cases h with | left e => cases e with | left d => cases d

theorem select (x f : T) : Red (wrap x ⬝ f) (f ⬝ I ⬝ (x ⬝ (K ⬝ loop))) :=
  (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ f) f from .single (.i rfl)).left _).left _))

theorem left (x : T) : Red (wrap x ⬝ K) I := (select x K).trans (.single .k)

theorem right (x : T) : Red (wrap x ⬝ (K ⬝ I)) (x ⬝ (K ⬝ loop)) :=
  (select x (K ⬝ I)).trans (.cons (.left .k) (.single (.i rfl)))

theorem opens (e : Red x I) : Red (wrap x ⬝ (K ⬝ I)) (K ⬝ loop) :=
  (right x).trans ((e.left _).trans (.single (.i rfl)))

theorem shuts (d : Dark x) : Dark (wrap x ⬝ (K ⬝ I)) :=
  (d.app _).pre (right x)

variable {n : Nat}
def input (p : Program n) (i : Fin n) (l r : Word) := wrap (parameter p i l r)

theorem data (p : Program n) (i : Fin n) (l r : Word) :
    (input p i l r).Closed true ∧ Idle (input p i l r) ∧ Red (input p i l r ⬝ K) I :=
  ⟨closed (parameter_closed ..),idle _,left _⟩

theorem hiddenRight (p : Program n) (i : Fin n) (l r : Word) :
    Hidden (input p i l r ⬝ (K ⬝ I)) := by
  by_cases h : Halts p i l r
  · exact .inr ⟨_,opens (success h),loop_dark⟩
  · exact .inl (shuts (failure h))

theorem neverBare (p : Program n) (i : Fin n) (l r : Word) :
    ¬ Bare (gate (input p i l r)) ∧ ¬ Bare (Unary.system (input p i l r)) := by
  have g : ¬ Bare (gate (input p i l r)) := by
    rintro ⟨t,_,f⟩
    exact noPeak (data p i l r).1 (hiddenRight ..) t (f _ (put_closed K)) (f _ (put_closed S))
  refine ⟨g,?_⟩
  rintro ⟨t,c,f⟩
  exact g ⟨t,c,fun x d => (f x d).map id (fun e => Unary.refines e)⟩

theorem tests (p : Program n) (i : Fin n) (l r : Word) (s : Bool) :
    (Admits (gate (input p i l r)) s ↔ Halts p i l r) ∧
    (Admits (Unary.system (input p i l r)) s ↔ Halts p i l r) := by
  have pos (h : Halts p i l r) : Admits (Unary.system (input p i l r)) s :=
    admits (ordinaryUnary _) (makeExit _ (left _) (opens (success h))) s
  have neg (h : Admits (gate (input p i l r)) s) : Halts p i l r := by
    apply Classical.byContradiction
    intro d
    exact reject (data p i l r).1 (shuts (failure d)) s h
  exact ⟨⟨neg,fun h => Unary.included (pos h)⟩,⟨fun h => neg (Unary.included h),pos⟩⟩

end Presentation.Choice.Mixed
