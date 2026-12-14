import SelectedPrefix

/-! Two marks share their original head name. Only one survives.
The last operand is still outside that mark. -/
namespace Selected.Controls
open WeakCL T Reading

def calls (i : Nat) (j : Nat) : T :=
  if j = 0 then .var i ⬝ K else .var i ⬝ S

def delayed (i : Nat) := K ⬝ (.var i ⬝ (I ⬝ K)) ⬝ (.var i ⬝ S) ⬝ I
def labels := K ⬝ .var 0 ⬝ .var 1 ⬝ I

theorem examplePath (i : Nat) :
    ∃ t, Red (delayed i) t ∧ Label (calls i) labels t ∧
      Heads (delayed i) (.var i ⬝ (I ⬝ K) ⬝ I) := by
  refine ⟨K ⬝ (.var i ⬝ K) ⬝ (.var i ⬝ S) ⬝ I,?_,?_,.single (.left .k)⟩
  · exact .single (.left (.left (.right (.right (.i rfl)))))
  · exact .app (.app (.app .k (.mark ⟨i,rfl⟩ rfl)) (.mark ⟨i,rfl⟩ rfl)) .id

theorem picked (i : Nat) :
    ∃ u, Part u (.var i ⬝ (I ⬝ K) ⬝ I) ∧ Spine Red u (calls i 0) ∧
      ∀ b, Red labels b → ∃ w, Heads b w ∧ tip w = .var 0 := by
  obtain ⟨_,e,p,h⟩ := examplePath i
  obtain ⟨j,u,l,g,_,keep⟩ := selected h (i := i) rfl e p
  obtain ⟨_,run,name⟩ := keep _ (.single (.left .k))
  cases run with
  | refl =>
    change T.var 0 = .var j at name
    cases name
    exact ⟨u,l,g,keep⟩
  | cons s => exact (Call.idle ⟨0,rfl⟩ ⟨_,s⟩).elim

theorem noReverse (i : Nat) :
    ¬ Spine Red (calls i 0) (.var i ⬝ (I ⬝ K)) := by
  intro s
  change Spine Red (.var i ⬝ K) _ at s
  cases s with
  | app _ e =>
    have k : ¬ ∃ v, Head K v := by rintro ⟨_,q⟩; cases q
    cases spineOfIdle k e

theorem wrongMark (f : Nat → T) (j : Nat) : ¬ Label f (.var j) K := by
  intro p
  cases p with
  | mark c => obtain ⟨_,e⟩ := c; cases e

theorem copied (j : Nat) :
    Red (S ⬝ K ⬝ I ⬝ .var j) (K ⬝ .var j ⬝ (I ⬝ .var j)) ∧
    ∀ b, Red (S ⬝ K ⬝ I ⬝ .var j) b → ∃ w, Heads b w ∧ tip w = .var j := by
  exact ⟨.single .s,fun _ r => winner (y := .var j) (.cons .s (.single .k)) rfl r⟩

end Selected.Controls
