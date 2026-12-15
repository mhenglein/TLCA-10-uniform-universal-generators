import TerminalReadout

/-! Concrete two-stack machines with no coding hypotheses. The same
    successful pattern can also carry a completely irrelevant reading. -/
namespace Terminal.Controls
open WeakCL T Presentation Presentation.Choice Four
open Output (Code Realizes)

def identity : Code := ⟨1,fun _ => .halt false,0⟩
def zero : Code := ⟨2,Fin.cases (.swap 1) (fun _ => .halt false),0⟩

theorem keep : Realizes identity id := fun _ => .halt rfl

theorem clear : Realizes zero (fun _ => 0) :=
  fun _ => .swap (j := (1 : Fin 2)) rfl (.halt rfl)

/-- Halting immediately leaves the original stack. No source works. -/
theorem rejects (one : Bool) :
    (¬ Admits (Unary.system (inputTerm identity)) one) ∧
    (¬ Admits (gate (inputTerm identity)) one) :=
  negative keep (fun j => ⟨j+1,fun n e => e ▸ Nat.lt_succ_self n⟩) one

/-- The state in an independent bracket can carry any specified number. -/
theorem planted (j : Nat) : ∃ t : Term 4, t.Closed ∧ Reads (view t) j := by
  let z : Plan := {
    cmd := fun _ => K
    start := loop ⬝ payload j
    zero := K
    cmds := fun _ => trivial
    init := ⟨loop_closed,payload_closed true j⟩
    base := trivial }
  refine ⟨put (initial z ⬝ K),put_closed _,?_⟩
  rw [view_put (show (initial z ⬝ K).Closed true from ⟨initial_closed z,trivial⟩)]
  exact ⟨z,[],[],⟨K,K,_,bracket z [] K K,.refl⟩,.refl _⟩

/-- Swapping first clears the output. The identity machine now reads
    all indices on the zero fibre. An extra fixed sibling can display
    any positive number, although that fibre is empty. -/
theorem accepts (j : Nat) :
    ∃ (x : Term 4) (q : Pattern 4), x.Closed ∧ holes q = 1 ∧
      (∀ t, t.Closed → (q.fill t).Closed) ∧
      Once.Produces (Unary.system (inputTerm zero)) x q ∧
      Once.Produces (gate (inputTerm zero)) x q ∧
      InPattern q 0 ∧ InPattern q (j+1) := by
  obtain ⟨t,c,d⟩ := planted (j+1)
  have ok := success_on (j := 0) clear keep (fun k => ⟨k,rfl,rfl⟩)
  obtain ⟨cx,one,_,w⟩ := witnesses ok
  let x : Term 4 := put (source push (decoder identity))
  let q := display (plan zero) push (decoder identity) (loop ⬝ payload 0)
  have a : Once.Produces (Unary.system (inputTerm zero)) x q := fun v b => (w v b).2.1
  obtain ⟨r,e,h⟩ := pattern_fibre clear (q := q) (x := x) Nat.zero_lt_one (.inl a)
  obtain ⟨_,_,eq⟩ := h 0
  change 0 = r at eq
  subst r
  obtain ⟨u,i,g⟩ := e
  exact ⟨x ◇ t,.app q (.fixed t),⟨cx,c⟩,one,
    fun v b => ⟨(w v b).1,c⟩,fun v b => pair (a v b) .refl,
    fun v b => pair (w v b).2.2 .refl,⟨u,.left i,g⟩,⟨view t,.right .here,.inl d⟩⟩

end Terminal.Controls
