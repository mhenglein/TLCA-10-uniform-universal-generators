import RowChecks

/-! One fixed set of states. Change only a string of zero constructors
    in a single deterministic state body. -/
namespace Signal
open Key
variable {n : Nat}

def setPad (p : Program n) (slot dest : Fin n) (k : Nat) : Program n :=
  ⟨p.start,fun q => if q = slot then .pad k dest else p.code q⟩

theorem sameRows (p : Program n) (slot dest : Fin n) (e f : Nat)
    (i : Fin (n+15)) (h : i ≠ encode (state slot)) :
    (table (setPad p slot dest e)).bodies i =
    (table (setPad p slot dest f)).bodies i := by
  have aux (a : Key n) (ne : a ≠ state slot) :
      bodies (setPad p slot dest e) a = bodies (setPad p slot dest f) a := by
    cases a with
    | state q =>
      have hn : q ≠ slot := fun eq => ne (congrArg state eq)
      simp only [bodies,setPad,ite_eq_right hn]
    | bit b => cases b <;> rfl
    | _ => rfl
  have ne : decode i ≠ state slot := fun eq => h ((encode_decode i).symm.trans (congrArg encode eq))
  exact congrArg (List.map write) (aux _ ne)

theorem padRow (p : Program n) (slot dest : Fin n) (e : Nat) :
    bodies (setPad p slot dest e) (state slot) =
      [♯(state dest) ⋄ zeros e (.var 2) ⋄ .var 1 ⋄ .var 0] := by
  simp only [bodies,setPad,ite_true,execute]

/-- Place the parameter and input on the active stack, separated by a one. -/
theorem header (p : Program n) (slot dest : Fin n) (e i : Nat)
    (h : p.code p.start = .push true slot) (ne : p.start ≠ slot) :
    let u := setPad p slot dest e
    Run u (initial u i) 0
      ⟨dest,List.replicate e false ++ true :: List.replicate i false,[]⟩ := by
  have first : (setPad p slot dest e).code p.start = .push true slot := by
    simp only [setPad,ite_eq_right ne,h]
  have second : (setPad p slot dest e).code slot = .pad e dest := by
    simp only [setPad,ite_true]
  exact .go first (.go second .stop)

end Signal
