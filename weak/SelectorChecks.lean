import SelectorRestore

/-! Inhabited and negative controls for the selector argument. -/
namespace Selector.Controls
open WeakCL T Reading

theorem peeled (x : T) (js : List Nat) :
    Red (supply (tower js.length x) js) x := by
  induction js with
  | nil => exact .refl
  | cons a l ih =>
    exact (supplyRed (js := l) (a := K ⬝ tower l.length x ⬝ .var a)
      (.single .k)).trans ih

theorem colored (i m l : Nat) :
    Paint (fun a b => a = .var i ∧ b = tower m S)
      (tower l (.var i)) (tower (l + m) S) := by
  rw [combine]
  induction l with
  | zero => exact .mark ⟨i,rfl⟩ ⟨rfl,rfl⟩
  | succ _ ih => exact .app .k ih

theorem rebuild (i m j : Nat) (js : List Nat) :
    Red (tower (j :: js).length (I ⬝ tower m S)) (tower ((j :: js).length + m) S) := by
  have n : ¬ Call (tower (j :: js).length (.var i)) := by rintro ⟨_,e⟩; cases e
  apply restore (colored i m (j :: js).length) n (peeled _ (j :: js)) (.refl)
  intro l _ g
  rw [← g.2]
  exact .single (.i rfl)

/-- An applied mark can literally fill a function K. Its symbolic
application can never give a bare variable. -/
theorem badHead (i : Nat) :
    Paint (fun _ _ => True) (.var i ⬝ I ⬝ S) (K ⬝ S) ∧
    ∀ js j, ¬ Red (supply (.var i ⬝ I ⬝ S) js) (.var j) := by
  refine ⟨.app (.mark ⟨i,rfl⟩ trivial) .s,?_⟩
  intro js j h
  cases (called ⟨i,rfl⟩ h).2

/-- Closing the chain with K permits a projection with no marks. -/
theorem wrongEnd :
    Paint (fun _ _ => False) (tower 1 K) (tower 1 K) ∧
    Red (supply (tower 1 K) [1,2,3]) (.var 2) := by
  refine ⟨.app .k .k,?_⟩
  exact .cons (.left (.left .k)) (.single .k)

theorem singletonPresent (i : Nat) : MaxCall (.var i) (K ⬝ .var i ⬝ I) :=
  ofAnswer (.single .k)

theorem singletonHidden (i j : Nat) : ¬ MaxCall (.var i) (.var j ⬝ .var i) := by
  intro g
  cases g with
  | left n | right n => exact n ⟨j,rfl⟩

end Selector.Controls
