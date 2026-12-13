import SharpMachine

/-! Halting maps to generation, with the same parameter for both
    versions of the fourth symbol and both pattern conventions. -/
namespace Presentation.Choice.Machine
open WeakCL T Four
variable {n : Nat} {p : Program n} {i : Fin n} {l r : Word}

def parameter (p : Program n) (i : Fin n) (l r : Word) := state p i l r ⬝ I ⬝ I

theorem parameter_closed (p : Program n) (i : Fin n) (l r : Word) :
    (parameter p i l r).Closed true := by
  have c : (runner p).Closed true := (start_closed p i).1.1.1
  exact ⟨⟨⟨⟨⟨⟨c,c⟩,tag_closed _⟩,pack_closed l⟩,pack_closed r⟩,rfl⟩,rfl⟩

theorem success (h : Halts p i l r) : Red (parameter p i l r) I := by
  obtain ⟨b,run⟩ := h
  apply (((simulate run).left I).left I).trans
  cases b with
  | true => exact .single .k
  | false => exact .cons (.left .k) (.single (.i rfl))

theorem failure (h : ¬ Halts p i l r) : Shield.Dark (parameter p i l r) :=
  ((darkOfNoRun h).app I).app I

theorem transfer (P : T → Prop)
    (yes : ∀ m, Red m I → P m)
    (no : ∀ m, m.Closed true → Shield.Dark m → ¬ P m) :
    P (parameter p i l r) ↔ Halts p i l r := by
  refine ⟨fun h => Classical.byContradiction fun g => ?_,fun h => yes _ (success h)⟩
  exact no _ (parameter_closed ..) (failure g) h

theorem gate_iff (p : Program n) (i : Fin n) (l r : Word) (s : Bool) :
    Admits (gate (parameter p i l r)) s ↔ Halts p i l r :=
  transfer (fun m => Admits (gate m) s) (fun _ g => positive g s) (fun _ c d => negative c d s)

theorem unary_iff (p : Program n) (i : Fin n) (l r : Word) (s : Bool) :
    Admits (Unary.system (parameter p i l r)) s ↔ Halts p i l r :=
  transfer (fun m => Admits (Unary.system m) s) (fun _ g => (Unary.generates g).admits s)
    (fun _ c d => Unary.excluded c d s)

theorem gateBare_iff (p : Program n) (i : Fin n) (l r : Word) :
    Bare (gate (parameter p i l r)) ↔ Halts p i l r :=
  transfer (fun m => Bare (gate m)) (fun _ g => ⟨_,put_closed seed,reaches g⟩)
    (fun _ c d h => negative c d true (h.admits true))

theorem unaryBare_iff (p : Program n) (i : Fin n) (l r : Word) :
    Bare (Unary.system (parameter p i l r)) ↔ Halts p i l r :=
  transfer (fun m => Bare (Unary.system m)) (fun _ g => Unary.generates g)
    (fun _ c d h => Unary.excluded c d true (h.admits true))

def spinning : Program 1 := fun _ => .swap 0

theorem never {q l r} : ¬ Halts spinning q l r := by
  rintro ⟨_,run⟩
  induction run with
  | halt h | push h _ _ | nil h _ _ | cons h _ _ => cases h
  | swap _ _ ih => exact ih

theorem controls (s : Bool) :
    Admits (gate (parameter test 0 [] [])) s ∧
    Admits (Unary.system (parameter test 0 [] [0])) s ∧
    ¬ Admits (gate (parameter spinning 0 [] [])) s ∧
    ¬ Admits (Unary.system (parameter spinning 0 [] [])) s :=
  ⟨(gate_iff ..).mpr ⟨_,test_nil⟩,(unary_iff ..).mpr ⟨_,test_cons ..⟩,
    fun h => never ((gate_iff ..).mp h),fun h => never ((unary_iff ..).mp h)⟩

end Presentation.Choice.Machine
