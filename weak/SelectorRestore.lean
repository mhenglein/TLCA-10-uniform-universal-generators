import SelectorChain

/-! What the caller must prove about a saved input to restore the exact
chain. Also isolate the exceptional two-place projection onto a bare K. -/
namespace Selector
open WeakCL T Reading
variable {x y u v : T} {i n : Nat} {js : List Nat} {L : T → T → Prop}

theorem survives (e : Red x y) (n : i ∉ js) (h : Red (supply x js) (.var i)) :
    MaxCall (.var i) y :=
  singleton n (answerRed h (supplyRed e))

theorem bareK (q : Paint L x K) (nc : ¬ Call x) (h : Red (supply x js) (.var i)) :
    x = K ∧ ∃ j, js = [i,j] := by
  cases q with
  | mark c _ => exact (nc c).elim
  | k =>
    refine ⟨rfl,?_⟩
    match js with
    | [] => cases ofAnswer h
    | [a] =>
      have idle : ¬ ∃ t, Head (K ⬝ .var a) t := by
        rintro ⟨_,e⟩
        cases e with | left e => cases e
      cases spineOfIdle idle (show Red (K ⬝ .var a) (.var i) from h)
    | a :: j :: l =>
      have k := answerRed h (supplyRed (js := l)
        (a := K ⬝ .var a ⬝ .var j) (.single .k))
      obtain ⟨rfl,e⟩ := called ⟨a,rfl⟩ k
      cases e
      exact ⟨j,rfl⟩

theorem lower (q : Paint L x (tower n S)) (nc : ¬ Call x)
    (h : Red (supply x js) (.var i)) :
    ∃ m, m < n ∧ n = js.length + m ∧ L (.var i) (tower m S) := by
  obtain ⟨m,l,e,f⟩ := recover q h
  refine ⟨m,?_,l,f⟩
  cases js with
  | nil => exact (nc (e ▸ (show Call (tower 0 (.var i)) from ⟨i,rfl⟩))).elim
  | cons => simp only [List.length_cons] at l; omega

theorem underTower (h : Red x y) (n : Nat) : Red (tower n x) (tower n y) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .app .refl ih

theorem combine (l m : Nat) (x : T) : tower (l + m) x = tower l (tower m x) := by
  induction l with
  | zero => rw [Nat.zero_add]; rfl
  | succ _ ih => rw [Nat.succ_add, tower, ih]; rfl

/-- The selected mark is on a strictly shorter chain. Its literal
restoration is precisely the induction hypothesis needed at this frame. -/
theorem restore (q : Paint L x (tower n S)) (nc : ¬ Call x)
    (h : Red (supply x js) (.var i)) (p : Red u (tower js.length v))
    (below : ∀ m, m < n → L (.var i) (tower m S) → Red v (tower m S)) :
    Red u (tower n S) := by
  obtain ⟨m,d,e,f⟩ := lower q nc h
  rw [e,combine]
  exact p.trans (underTower (below m d f) _)

end Selector
