import SelectorSingle

/-! The chain Kⁿ S seen through arbitrary fillings of variable calls.
The projection may be delayed by any finite list of variable operands. -/
namespace Selector
open WeakCL T Reading

def tower : Nat → T → T
  | 0, x => x
  | n+1, x => K ⬝ tower n x

/-- An arbitrary relation L supplies the disjoint marks. No variable
is left unmarked. The call need not be maximal. -/
inductive Paint (L : T → T → Prop) : T → T → Prop where
  | k : Paint L K K
  | s : Paint L S S
  | id : Paint L I I
  | mark {x t} : Call x → L x t → Paint L x t
  | app {x y a b} : Paint L x a → Paint L y b → Paint L (x ⬝ y) (a ⬝ b)

variable {i n : Nat} {x y t a b : T} {js : List Nat} {L : T → T → Prop}

theorem supplyRed (h : Red a b) : Red (supply a js) (supply b js) := by
  induction js generalizing a b with
  | nil => exact h
  | cons j js ih => exact ih (h.left _)

theorem answerRed (h : Red x (.var i)) (p : Red x y) : Red y (.var i) := by
  obtain ⟨_,f,g⟩ := h.join p
  cases f with
  | refl => exact g
  | cons e => cases e

theorem called (c : Call x) (h : Red (supply x js) (.var i)) :
    js = [] ∧ x = .var i := by
  induction js generalizing x with
  | nil =>
    have e := spineOfIdle c.idle (show Red x (.var i) from h)
    cases e
    exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have p := (ih (x := x ⬝ .var j) c h).2
    cases p

theorem noS (h : Red (supply S js) (.var i)) : False := by
  match js with
  | [] => cases ofAnswer h
  | [a] =>
    have idle : ¬ ∃ t, Head (S ⬝ .var a) t := by
      rintro ⟨_,e⟩
      cases e with | left e => cases e
    cases spineOfIdle idle (show Red (S ⬝ .var a) (.var i) from h)
  | [a, b] =>
    have idle : ¬ ∃ t, Head (S ⬝ .var a ⬝ .var b) t := by
      rintro ⟨_,e⟩
      cases e with | left e => cases e with | left e => cases e
    cases spineOfIdle idle (show Red (S ⬝ .var a ⬝ .var b) (.var i) from h)
  | a :: b :: c :: ds =>
    have k := answerRed h (supplyRed (js := ds) (a := S ⬝ .var a ⬝ .var b ⬝ .var c)
      (.single .s))
    have e := (called ⟨a,rfl⟩ k).2
    cases e

private theorem answerK (h : Red (supply (K ⬝ x) js) (.var i)) :
    ∃ j l, js = j :: l ∧ Red (supply x l) (.var i) := by
  cases js with
  | nil =>
    have idle : ¬ ∃ t, Head (K ⬝ x) t := by
      rintro ⟨_,e⟩
      cases e with | left e => cases e
    cases spineOfIdle idle (show Red (K ⬝ x) (.var i) from h)
  | cons j js =>
    exact ⟨j,js,rfl,answerRed h (supplyRed (js := js)
      (a := K ⬝ x ⬝ .var j) (.single .k))⟩

private theorem marked (c : Call x) (f : L x (tower n S))
    (p : Red (supply x js) (.var i)) :
    ∃ m, n = js.length + m ∧ x = tower js.length (.var i) ∧ L (.var i) (tower m S) := by
  obtain ⟨rfl,rfl⟩ := called c p
  exact ⟨n,(Nat.zero_add n).symm,rfl,f⟩

theorem recover (q : Paint L x (tower n S)) (p : Red (supply x js) (.var i)) :
    ∃ m, n = js.length + m ∧ x = tower js.length (.var i) ∧ L (.var i) (tower m S) := by
  induction n generalizing x js with
  | zero =>
    change Paint L x S at q
    cases q with
    | s => exact (noS p).elim
    | mark c f => exact marked c f p
  | succ n ih =>
    change Paint L x (K ⬝ tower n S) at q
    cases q with
    | mark c f => exact marked c f p
    | app l r =>
      cases l with
      | mark c _ =>
        have e := (called (x := _ ⬝ _) c p).2
        cases e
      | k =>
        obtain ⟨j,w,rfl,h⟩ := answerK p
        obtain ⟨m,b,rfl,g⟩ := ih r h
        exact ⟨m,by simp only [List.length_cons]; omega,rfl,g⟩

end Selector
