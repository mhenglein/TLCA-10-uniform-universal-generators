import Row

/-! A protected prefix of the counter is consumed only by pulses.
    No constraints apply below that prefix. -/
namespace Signal
open WeakCL Key
variable {n : Nat} {p : Program n} {w x y : T n} {j f b : Nat} {c : Config n}

def light : T n → Nat
  | .sym .mark => 0
  | .sym _ => 1
  | .var _ => 1
  | .app a b => light a + light b

inductive Prefix : Nat → T n → Prop
  | zero (x : T n) : Prefix 0 x
  | more {m : Nat} {x : T n} : Prefix m x → Prefix (m+1) (♯pay ⋄ x)

theorem Prefix.size (h : Prefix j x) : j ≤ light x := by
  induction h with
  | zero => exact Nat.zero_le _
  | more _ ih => simp only [light]; omega

theorem Prefix.step (h : Prefix j x) (e : Step p x y) : Prefix j y := by
  induction h generalizing y with
  | zero => exact .zero _
  | more _ ih =>
    cases e with
    | left e => cases e
    | right e => exact .more (ih e)

theorem stackStill {r : Word} (e : Step p (stack r) x) : False := by
  induction r generalizing x with
  | nil => cases e
  | cons a r ih =>
    cases e with
    | left e => cases e
    | right e => exact ih e

theorem coreStill {q : Fin n} {r l : Word}
    (e : Step p (♯(state q) ⋄ stack r ⋄ stack l) x) : False := by
  cases e with
  | left e =>
    cases e with
    | left e => cases e
    | right e => exact stackStill e
  | right e => exact stackStill e

def readHead (e u v : Fin n) (r : Word) : T n :=
  stack r ⋄ (♯(state e) ⋄ ♯Key.nil) ⋄ ♯(state u) ⋄ ♯(state v)

theorem readStep {e u v : Fin n} {r : Word} (h : Step p (readHead e u v r) y) :
    ∀ l, y ⋄ stack l ⋄ w = machine (move (.pop e u v) r l) w := by
  intro l
  cases r with
  | nil =>
    cases h with
    | empty => rfl
    | right e => cases e
    | left e =>
      cases e with
      | right e => cases e
      | left e =>
        cases e with
        | left e => cases e
        | right e => cases e <;> rename_i e <;> cases e
  | cons a r =>
    cases a <;> cases h
    all_goals first | rfl | skip
    all_goals
      rename_i e
      repeat' first | exact (stackStill e).elim | (cases e <;> rename_i e)

/-- The configured machine, or the unique intermediate step of a
    pop or a pulse. The parameter f measures protected layers in excess
    of the remaining pulse bound. -/
inductive Stage (p : Program n) (f : Nat) : T n → Prop
  | ready {c : Config n} {b : Nat} {w : T n} : Bounded p c b → Prefix (f+b) w → Stage p f (machine c w)
  | read {e u v r l} {b : Nat} {w : T n} : Bounded p (move (.pop e u v) r l) b →
      Prefix (f+b) w → Stage p f (readHead e u v r ⋄ stack l ⋄ w)
  | payOne {q r l} {b : Nat} {w : T n} : Bounded p ⟨q,r,l⟩ b → Prefix (f+b) w →
      Stage p f (♯pay ⋄ w ⋄ (♯(state q) ⋄ stack r ⋄ stack l))

theorem Stage.size (h : Stage p f x) : f ≤ light x := by
  cases h with
  | ready _ g | read _ g | payOne _ g =>
    have := g.size
    simp only [machine,light]
    omega

private theorem fire {q : Fin n} {r l : Word} (a : Bounded p ⟨q,r,l⟩ b)
    (g : Prefix (f+b) w) : Stage p f (execute (p.code q) (stack r) (stack l) w) := by
  cases h : p.code q with
  | swap j => exact .ready (smaller a h).2 g
  | push d j => exact .ready (smaller a h).2 g
  | pad k j =>
    rw [execute,zeros_stack]
    exact .ready (smaller a h).2 g
  | pop e u v => exact .read (smaller a h).2 g
  | pulse j =>
    have hi : 1 ≤ b := (smaller a h).1
    have r := (smaller a h).2
    have eq : f+b = f+(b-1)+1 := by omega
    rw [eq] at g
    cases g with
    | more g => exact .payOne r g

theorem Stage.step (h : Stage p f x) (e : Step p x y) : Stage p f y := by
  cases h with
  | @ready c b w a g =>
    cases c
    cases e with
    | run => exact fire a g
    | left e => exact (coreStill e).elim
    | right e => exact .ready a (g.step e)
  | @read i u v r l b w a g =>
    cases e with
    | right e => exact .read a (g.step e)
    | left e =>
      cases r <;> cases e with
      | right e => exact (stackStill e).elim
      | left e =>
        rw [readStep (w := w) e l]
        exact .ready a g
  | payOne a g =>
    cases e with
    | more => exact .ready a g
    | right e => exact (coreStill e).elim
    | left e =>
      cases e with
      | left e => cases e
      | right e => exact .payOne a (g.step e)

theorem machineBound (a : Bounded p c b) (g : Prefix j w)
    (r : Path p (machine c w) y) : j ≤ b + light y := by
  by_cases hi : j ≤ b
  · omega
  have t : j - b + b = j := by omega
  have h : Stage p (j-b) (machine c w) := .ready a (by rw [t]; exact g)
  suffices Stage p (j-b) y by have := this.size; omega
  generalize machine c w = x at h r
  induction r with
  | refl => exact h
  | cons e _ ih => exact ih (h.step e)

end Signal
