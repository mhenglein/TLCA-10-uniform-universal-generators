import MachineChecks

/-! The fourth symbol may have positive arity as well. -/
namespace Presentation.Choice.Unary
open WeakCL T Four
variable {m : T} {x y : Term 4} {d : T}

def sizes : Fin 4 → Nat :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 1 (fun _ => 1)))

def liftBody {α : Type} : Tree 4 α → Tree 4 (Fin 1)
  | .sym j => .sym j
  | .param _ => .sym 0
  | .app a b => liftBody a ◇ liftBody b

def useArg {α : Type} (r : Tree 4 α) : Tree 4 (Fin 1) := liftBody r ◇ .param 0

/-- Only applied to the rows of Four.gate. Row 3 has no parameters. -/
def promote (R : System 4) : System 4 := ⟨sizes,
  Fin.cases [kBody] (Fin.cases [sBody]
    (Fin.cases [iBody] (fun _ => (R.bodies 3).map useArg)))⟩

abbrev system (m : T) := promote (gate m)

theorem lift_put {α : Type} (t : T) : liftBody (put t : Tree 4 α) = put t := by
  induction t with
  | app _ _ l r => simp only [put,liftBody,l,r]
  | _ => rfl

theorem rules (m : T) : (system m).bodies 3 =
    [put (m ⬝ K) ◇ .param (0 : Fin 1), put (m ⬝ (K ⬝ I)) ◇ .param (0 : Fin 1)] := by
  change [useArg (put (m ⬝ K) : Tree 4 (Fin 0)),useArg (put (m ⬝ (K ⬝ I)) : Tree 4 (Fin 0))] = _
  simp only [useArg,lift_put]

private theorem use_put (σ : Fin 1 → Term 4) (t : T) :
    subst σ (useArg (put t : Tree 4 (Fin 0))) = put t ◇ σ 0 := by
  rw [useArg,lift_put,subst,subst_put]
  rfl

theorem refines (e : Step (system m) x y) : Step (gate m) x y := by
  induction e with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | @fire j xs r h =>
    cases j using Fin.cases with
    | zero => exact .fire (R := gate m) 0 xs h
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .fire (R := gate m) 1 xs h
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .fire (R := gate m) 2 xs h
        | succ j =>
          have eq : j = 0 := Subsingleton.elim ..
          cases eq
          change r ∈ (((alternatives m).map (put (α := Fin 0))).map useArg) at h
          obtain ⟨r',mem,rfl⟩ := List.mem_map.mp h
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
          erw [use_put]
          exact .left (putStep (.pick ht))

theorem included (h : Admits (system m) s) : Admits (gate m) s := by
  obtain ⟨x,p,u,o,f⟩ := h
  exact ⟨x,p,u,o,fun t c => (f t c).map id (fun e => refines e)⟩

private theorem ski {a b : T} (h : Red a b) : Path (system m) (put a) (put b) := by
  apply Star.map (R := WeakCL.Step true) (Q := Step (system m)) h put
  intro f g e
  induction e with
  | @k a b =>
    let σ : Fin 2 → Term 4 := Fin.cases (put b) (fun _ => put a)
    exact .fire (R := system m) 0 σ (r := kBody) (.head _)
  | @s a b c =>
    let σ : Fin 3 → Term 4 := Fin.cases (put c) (Fin.cases (put b) (fun _ => put a))
    exact .fire (R := system m) 1 σ (r := sBody) (.head _)
  | @i a => exact .fire (R := system m) 2 (fun _ => put a) (r := iBody) (.head _)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

private theorem pick (a : T) (h : d ∈ alternatives m) :
    Step (system m) (put (Z ⬝ a)) (put (d ⬝ a)) := by
  have mem : useArg (put (α := Fin 0) d) ∈ (system m).bodies 3 :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨d,h,rfl⟩,rfl⟩
  have r := Step.fire (R := system m) 3 (fun _ => put a) mem
  erw [use_put] at r
  exact r

private theorem branch_spec (h : Red m I) (u f a : T) :
    Path (system m) (put (branch u f ⬝ a)) (put u) ∧
    Path (system m) (put (branch u f ⬝ a)) (put (f ⬝ a)) := by
  have eval : Red (branch u f ⬝ a) (Z ⬝ u ⬝ (f ⬝ a)) :=
    .cons .s (.cons (.left .s) (.cons (.left (.left .k)) (.single (.left (.right .k)))))
  have go (t : T) (mem : m ⬝ t ∈ alternatives m) :
      Path (system m) (put (branch u f ⬝ a)) (put (t ⬝ u ⬝ (f ⬝ a))) := by
    have r : Red (m ⬝ t) t := (h.left _).trans (.single (.i rfl))
    exact (ski eval).trans (.cons (.left (pick u mem)) (ski ((r.left u).left (f ⬝ a))))
  have take : Red (K ⬝ u ⬝ (f ⬝ a)) u := .single .k
  have skip : Red (K ⬝ I ⬝ u ⬝ (f ⬝ a)) (f ⬝ a) :=
    .cons (.left .k) (.single (.i rfl))
  exact ⟨(go K (by simp [alternatives])).trans (ski take),
    (go (K ⬝ I) (by simp [alternatives])).trans (ski skip)⟩

private theorem menu_spec (h : Red m I) (us : List T) (a : T) :
    Path (system m) (put (menu us ⬝ a)) (put (a ⬝ a ⬝ (a ⬝ a))) ∧
    ∀ t ∈ us, Path (system m) (put (menu us ⬝ a)) (put t) := by
  induction us with
  | nil => exact ⟨ski (fork_red a),by simp⟩
  | cons u us ih =>
    obtain ⟨p,q⟩ := branch_spec h u (menu us) a
    refine ⟨q.trans ih.1,fun t mem => ?_⟩
    rcases List.mem_cons.mp mem with e|e
    · cases e; exact p
    · exact q.trans (ih.2 _ e)

theorem generates (h : Red m I) : Bare (system m) := by
  refine ⟨_,put_closed seed,fun t c => ?_⟩
  have spec := menu_spec h atoms (menu atoms)
  induction t with
  | param => cases c
  | app _ _ l r => exact spec.1.trans (pair (l c.1) (r c.2))
  | sym j =>
    cases j using Fin.cases with
    | zero => exact spec.2 K (.head _)
    | succ j =>
      cases j using Fin.cases with
      | zero => exact spec.2 S (.tail _ (.head _))
      | succ j =>
        cases j using Fin.cases with
        | zero => exact spec.2 I (.tail _ (.tail _ (.head _)))
        | succ j =>
          have eq : j = 0 := Subsingleton.elim ..
          cases eq
          exact spec.2 Z (.tail _ (.tail _ (.tail _ (.head _))))

theorem excluded (c : m.Closed true) (d : Shield.Dark m) (s : Bool) :
    ¬ Admits (system m) s := fun h => negative c d s (included h)

theorem undecidable (s : Bool) {n} (p : Machine.Program n) (i : Fin n) :
    ¬ Machine.Decides p i (fun R => Admits (promote R) s) :=
  Machine.noSeparator _ (fun _ r => (generates r).admits s) (fun _ c d => excluded c d s) p i

theorem bareUndecidable {n} (p : Machine.Program n) (i : Fin n) :
    ¬ Machine.Decides p i (fun R => Bare (promote R)) :=
  Machine.noSeparator _ (fun _ r => generates r)
    (fun _ c d b => excluded c d true (b.admits true)) p i

theorem both : Bare (system I) ∧ ¬ Uniform (system loop) :=
  ⟨generates .refl,excluded loop_closed loop_dark false⟩

end Presentation.Choice.Unary
