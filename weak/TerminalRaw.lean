import TerminalProgram

/-! Unreduced answers. All substitutions below are ordinary simultaneous
    substitutions. In particular a variable in the template stands for
    an arbitrary term, even one containing unresolved choices. -/
namespace Terminal
open WeakCL T Presentation

def sub (ρ : Nat → T) : T → T
  | .var i => ρ i
  | .app f a => sub ρ f ⬝ sub ρ a
  | K => K
  | S => S
  | I => I

variable {x y z u v t : T} {p : Plan} {s : List Bool}

theorem sub_closed (ρ : Nat → T) (h : x.Closed true) : sub ρ x = x := by
  induction x with
  | var => cases h
  | app _ _ f a => simp only [sub, f h.1, a h.2]
  | _ => rfl

theorem sub_red (ρ : Nat → T) (r : Red x y) : Red (sub ρ x) (sub ρ y) := by
  refine r.map _ ?_
  intro a b e
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ f => exact .left f
  | right _ f => exact .right f

def stageable (p : Plan) (s : List Bool) (u : T) :=
  ∃ q, Red u (stage p s q)

theorem stageable.subst (g : stageable p s u) (ρ : Nat → T) :
    stageable p s (sub ρ u) := by
  obtain ⟨q,e⟩ := g
  refine ⟨sub ρ q,?_⟩
  have l := sub_red ρ e
  change Red _ (sub ρ (ctrl p) ⬝ sub ρ (stateWord p s) ⬝ sub ρ q) at l
  rw [sub_closed ρ (ctrl_closed p),sub_closed ρ (state_closed p s)] at l
  exact l

theorem stageable.partialHead (g : stageable p s u) :
    ∃ a b, Heads u (S ⬝ a ⬝ b) := by
  obtain ⟨q,e⟩ := g
  obtain ⟨_,_,l⟩ := partial_stage p s q
  obtain ⟨_,r,d⟩ := HeadBound.project (e.trans l)
  cases d with | app d _ =>
    cases d with | app d _ =>
      cases d
      exact ⟨_,_,r⟩

/-- The first path stops *before* consuming c. At every subsequent
    intermediate state, the second child remains untouched. -/
structure Answer (p : Plan) (s : List Bool) (u : T) where
  a : T
  b : T
  e : T
  f : T
  enter : Heads u (S ⬝ a ⬝ b)
  next : Heads a (S ⬝ e ⬝ f)
  finish : Heads e I
  left : ∀ c, stageable p (false :: s) (f ⬝ c)
  right : ∀ c, stageable p (true :: s) (b ⬝ c)

theorem answer_exists (g : stageable p s u) (x : T) :
    Nonempty (Answer p s (u ⬝ x)) := by
  obtain ⟨q,r⟩ := g
  obtain ⟨_,l,d⟩ := HeadBound.project ((r.left x).trans (bracket p s q x))
  cases d with | app d rb =>
    cases d with | app d ra =>
      cases d
      obtain ⟨_,l',d⟩ := HeadBound.project ra
      cases d with | app d rf =>
        cases d with | app d re =>
          cases d
          obtain ⟨_,l'',d⟩ := HeadBound.project re
          cases d
          exact ⟨⟨_,_,_,_,l,l',l'',
            fun c => ⟨_,(rf.left c).trans (arm_run p s q x c false)⟩,
            fun c => ⟨_,(rb.left c).trans (arm_run p s q x c true)⟩⟩⟩

def shift (t : T) := sub (fun i => .var (i+2)) t
def save (ρ : Nat → T) (x c : T) : Nat → T
  | 0 => x
  | 1 => c
  | i+2 => ρ i

theorem restore (ρ : Nat → T) (x c t : T) :
    sub (save ρ x c) (shift t) = sub ρ t := by
  induction t with
  | app l r f a =>
    change sub (save ρ x c) (shift l) ⬝ sub (save ρ x c) (shift r) = sub ρ l ⬝ sub ρ r
    rw [f,a]
  | _ => rfl

structure Frame (p : Plan) (s : List Bool) where
  term : T
  good : stageable p s term

def input (t : T) := shift t ⬝ .var 0
noncomputable def Frame.reply (u : Frame p s) : Answer p s (input u.term) :=
  Classical.choice (answer_exists (u.good.subst (fun i => .var (i+2))) (.var 0))

noncomputable def Frame.son (u : Frame p s) : (b : Bool) → Frame p (b :: s)
  | false => ⟨u.reply.f ⬝ .var 1, u.reply.left _⟩
  | true => ⟨u.reply.b ⬝ .var 1, u.reply.right _⟩

noncomputable def raw (p : Plan) : (s : List Bool) → Frame p s
  | [] => ⟨first p, p.zero, first_run p⟩
  | b :: s => (raw p s).son b

theorem start_raw (p : Plan) (ρ : Nat → T) :
    sub ρ (raw p []).term = first p := sub_closed ρ (first_closed p)

theorem sub_input (ρ : Nat → T) (x c t : T) :
    sub (save ρ x c) (input t) = sub ρ t ⬝ x := congrArg (· ⬝ x) (restore ρ x c t)

theorem sub_head (ρ : Nat → T) (g : Head x y) : Head (sub ρ x) (sub ρ y) := by
  induction g with
  | s => exact .s
  | k => exact .k
  | i => exact .i
  | left _ l => exact .left l

theorem sub_heads (ρ : Nat → T) (r : Heads x y) : Heads (sub ρ x) (sub ρ y) :=
  r.map _ (fun e => sub_head ρ e)

theorem heads_left (r : Heads x y) (u : T) : Heads (x ⬝ u) (y ⬝ u) :=
  r.map (· ⬝ u) (fun e => Head.left e)

theorem heads_red (r : Heads x y) : Red x y := by
  refine r.map id ?_
  intro a b e
  induction e with
  | s => exact .s
  | k => exact .k
  | i => exact .i rfl
  | left _ l => exact .left l

end Terminal
