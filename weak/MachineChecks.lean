import MachineRun

namespace Presentation.Choice
open WeakCL Four

/-- A closed term generating targets without any fixed surroundings. -/
def Bare {n} (R : System n) :=
  ∃ g : Term n, g.Closed ∧ ∀ t, t.Closed → Path R g t

theorem bare_iff {n} (R : System n) : Bare R ↔
    ∃ g : Term n, g.Closed ∧ (∀ j, Path R g (.sym j)) ∧ Path R g (g ◇ g) := by
  constructor
  · rintro ⟨g,c,h⟩
    exact ⟨g,c,fun j => h _ (show (Tree.sym j : Term n).Closed from trivial),h _ ⟨c,c⟩⟩
  · rintro ⟨g,c,atoms,copy⟩
    refine ⟨g,c,fun t h => ?_⟩
    induction t with
    | param => cases h
    | sym j => exact atoms j
    | app _ _ l r => exact copy.trans (pair (l h.1) (r h.2))

theorem Bare.admits {n} {R : System n} (b : Bare R) (s : Bool) : Admits R s := by
  obtain ⟨g,_,h⟩ := b
  exact ⟨g,.hole,Nat.zero_lt_one,fun _ => rfl,h⟩

namespace Machine
open T

theorem noBare {n} (p : Program n) (i : Fin n) : ¬ Decides p i Bare := by
  refine noSeparator _ (fun _ h => ⟨_,put_closed seed,reaches h⟩) ?_ p i
  exact fun _ c d b => negative c d true (b.admits true)

/-- A real branch on the symbol read. It accepts empty input and
    rejects nonempty input after a swap and a push. -/
def test : Program 5 := Fin.cases (.pop 1 (fun _ => 2))
  (Fin.cases (.halt true) (Fin.cases (.swap 3)
    (Fin.cases (.push 4 4) (fun _ => .halt false))))

theorem test_nil : Run test 0 [] [] true :=
  .nil (j := 1) (next := fun _ => 2) rfl (.halt rfl)

theorem test_cons (a : Digit) (r : Word) : Run test 0 [] (a::r) false :=
  .cons (j := 1) (next := fun _ => 2) rfl
    (.swap (j := 3) rfl (.push (a := 4) (j := 4) rfl (.halt rfl)))

theorem accept : Red (start test 0 ⬝ pack []) K := simulate test_nil
theorem reject : Red (start test 0 ⬝ quoteWord (K ⬝ S)) (K ⬝ I) :=
  simulate (test_cons 3 [0,1])

theorem yesInstance : Bare (gate I) := ⟨_,put_closed seed,reaches .refl⟩
theorem noInstance (s : Bool) : ¬ Admits (gate loop) s := negative loop_closed loop_dark s

end Machine
end Presentation.Choice
