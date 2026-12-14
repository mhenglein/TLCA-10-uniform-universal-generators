import TerminalCall

/-! Projection between instruction boundaries. Only a completed answer or
    a single actual head step recurses, always with fewer steps remaining. -/
namespace Terminal
open WeakCL T

variable {p : Plan} {P : T → Prop} {n : Nat} {x y z u t : T} {w : Stack p P}

private def variableHead : T → Prop
  | a ⬝ _ => variableHead a
  | .var _ => True
  | _ => False

private theorem underStack (w : Stack p P) (v : variableHead x)
    (g : Tick (choices p) (loopA w x) y) :
    ∃ z, Tick (choices p) x z ∧ y = loopA w z := by
  induction w generalizing x with
  | nil => exact ⟨_,g,rfl⟩
  | cons a _ ih =>
    obtain ⟨_,e,rfl⟩ := ih (x := x ⬝ a.val.1) v g
    cases e with
    | left h => exact ⟨_,h,rfl⟩
    | k | s | i => cases v

private theorem onVariable (pk : P K) (j : Nat) (w : Stack p P)
    (f : Flight p n (loopA w (.var j)) t) :
    Advance p P n (loopB w (image p j)) t := by
  cases f with
  | stop g =>
    exact ⟨_,_,.refl,.inl (stackFinish (x' := .var j) g (by
      intro _ l
      cases l
      exact .var j))⟩
  | more e f =>
    obtain ⟨_,q,rfl⟩ := underStack w (x := .var j) trivial e
    cases q with
    | pick mem =>
      change _ ∈ [first p,second p] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · have d : Dec p P (first p) reset := by
          rw [← start_raw p (fun _ => K)]
          exact .frame [] _ (fun _ => K) (fun _ => .k) (fun _ => pk)
        exact ⟨_,_,stackRed w (second_run p),.inr ⟨_,Nat.lt_succ_self _,onStack w d,f⟩⟩
      · exact ⟨_,_,.refl,.inr ⟨_,Nat.lt_succ_self _,
          onStack w (Dec.pure p P (second_closed p)),f⟩⟩

private theorem onI (w : Stack p P) (f : Flight p n (loopA w I) t) :
    Advance p P n (loopB w I) t := by
  cases w with
  | nil =>
    change Flight p n I t at f
    cases f with
    | stop g => cases g; exact ⟨_,_,.refl,.inl .i⟩
    | more e _ => cases e
  | cons a w =>
    apply advanceStep w (Head.i (a := a.val.1)) (.single (.i rfl)) a.property f
    intro u l
    cases l with | app g q =>
      cases g
      exact .app .i a.property q

private theorem onK (w : Stack p P) (f : Flight p n (loopA w K) t) :
    Advance p P n (loopB w K) t := by
  cases w with
  | nil =>
    change Flight p n K t at f
    cases f with
    | stop g => cases g; exact ⟨_,_,.refl,.inl .k⟩
    | more e _ => cases e
  | cons a w =>
    cases w with
    | nil =>
      change Flight p n (K ⬝ a.val.1) t at f
      cases f with
      | stop g =>
        cases g with | app l q =>
          cases l
          exact ⟨_,_,.refl,.inl (.app .k a.property q)⟩
      | more e _ => cases e with | left h => cases h
    | cons b w =>
      apply advanceStep w (Head.k (a := a.val.1) (b := b.val.1))
        (.single (.k (b := b.val.2))) a.property f
      intro u d
      cases d with | app g r =>
        cases g with | app l q =>
          cases l
          exact .app (.app .k a.property q) b.property r

private theorem onS (w : Stack p P) (f : Flight p n (loopA w S) t) :
    Advance p P n (loopB w S) t := by
  cases w with
  | nil =>
    change Flight p n S t at f
    cases f with
    | stop g => cases g; exact ⟨_,_,.refl,.inl .s⟩
    | more e _ => cases e
  | cons a w =>
    cases w with
    | nil =>
      change Flight p n (S ⬝ a.val.1) t at f
      cases f with
      | stop g =>
        cases g with | app l q =>
          cases l
          exact ⟨_,_,.refl,.inl (.app .s a.property q)⟩
      | more e _ => cases e with | left h => cases h
    | cons b w =>
      cases w with
      | nil =>
        change Flight p n (S ⬝ a.val.1 ⬝ b.val.1) t at f
        cases f with
        | stop g =>
          cases g with | app l r =>
            cases l with | app h q =>
              cases h
              exact ⟨_,_,.refl,.inl (.app (.app .s a.property q) b.property r)⟩
        | more e _ => cases e with | left h => cases h with | left l => cases l
      | cons c w =>
        apply advanceStep w (Head.s (a := a.val.1) (b := b.val.1) (c := c.val.1))
          (.single .s) (.app (.app a.property c.property) (.app b.property c.property)) f
        intro u d
        cases d with | app g r =>
          cases g with | app l q =>
            cases l with | app h z =>
              cases h
              exact .app (.app (.app .s a.property z) b.property q) c.property r

/-- The current list of arguments is accumulated without spending steps.
    Only a frame may require the associated bounds on the projections. -/
theorem advance (pk : P K) (d : Dec p P x y) (w : Stack p P)
    (f : Flight p n (loopA w x) t) (h : Slots P (loopB w y)) :
    Advance p P n (loopB w y) t := by
  induction d generalizing w with
  | k => exact onK w f
  | s => exact onS w f
  | i => exact onI w f
  | var j => exact onVariable pk j w f
  | app _ a ih _ => exact ih (⟨(_, _),a⟩ :: w) f h
  | frame s ρ σ g ok _ =>
    cases w with
    | nil => exact ⟨_,_,.refl,.inl (noInputs s g ok f)⟩
    | cons a w =>
      cases w with
      | nil =>
        change Slots P (reset ⬝ a.val.2) at h
        exact ⟨_,_,.refl,.inl (oneInput s g ok a.property h.2 f)⟩
      | cons b w =>
        have l := stackSlots (w := w) (y := reset ⬝ a.val.2 ⬝ b.val.2) h
        exact twoInputs s w g ok a.property b.property l.1.2 l.2 f

theorem simulation (p : Plan) : Simulation p := by
  intro P pk x y t d r ok
  obtain ⟨n,f⟩ := flight_of_walk r
  clear r
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have h := ok .refl d f.walk
    obtain ⟨a,b,l,e⟩ := advance pk d [] f h
    rcases e with stop|⟨m,lt,g,q⟩
    · exact ⟨a,b,l,stop⟩
    · obtain ⟨_,_,r,u⟩ := ih m lt g (fun _ _ z => ok (l.trans z)) q
      exact ⟨_,_,l.trans r,u⟩

end Terminal
