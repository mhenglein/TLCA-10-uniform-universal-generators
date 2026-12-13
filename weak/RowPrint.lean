import Row

/-! Unbounded pulses pay for every finite buildTree construction. -/
namespace Signal
open WeakCL Key
variable {n : Nat} {p : Program n} {c d : Config n} {k i : Nat}

theorem payAll (run : Run p c k d) {m : Nat} (h : m < k) :
    Path p (machine c (fuel m)) (♯Key.unit) := by
  induction run generalizing m with
  | stop => omega
  | @go q r l k d op e _ ih =>
    apply Star.cons Step.run
    rw [e]
    cases op with
    | swap => exact ih (m := m) (by simp [hits] at h; exact h)
    | push => exact ih (m := m) (by simp [hits] at h; exact h)
    | pad =>
      rw [execute,zeros_stack]
      exact ih (m := m) (by simp [hits] at h; exact h)
    | pulse =>
      cases m with
      | zero => exact .single .done
      | succ m =>
        simp only [hits] at h
        exact .cons .more (ih (m := m) (by omega))
    | pop =>
      simp only [hits, Nat.zero_add] at h
      cases r with
      | nil => exact .cons (.left (.left .empty)) (ih h)
      | cons a r =>
        cases a with
        | false => exact .cons (.left (.left .zero)) (ih h)
        | true => exact .cons (.left (.left .one)) (ih h)

theorem chooseInput (p : Program n) (i : Nat) (w : T n) :
    Path p (♯choose ⋄ w ⋄ ♯Key.nil) (wrap i (machine (initial p i) w)) := by
  suffices ∀ r : Word, Path p (♯choose ⋄ w ⋄ stack r)
      (wrap i (♯(state p.start) ⋄ stack (List.replicate i false ++ r) ⋄ ♯Key.nil ⋄ w)) by
    simpa only [List.append_nil,initial,machine,stack] using this []
  induction i with
  | zero => exact fun _ => .single .beginRun
  | succ i ih =>
    intro r
    have eq : List.replicate (i+1) false ++ r = List.replicate i false ++ false :: r := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [eq]
    exact .cons .inc (pair .refl (ih (false::r)))

theorem framed {x y : T n} (i : Nat) (r : Path p x y) : Path p (wrap i x) (wrap i y) := by
  induction i with
  | zero => exact r
  | succ _ ih => exact pair .refl ih

theorem paid (h : Productive p i) (m : Nat) :
    Path p (♯choose ⋄ fuel m ⋄ ♯Key.nil) (wrap i ♯Key.unit) := by
  obtain ⟨_,_,b,r⟩ := h m
  exact (chooseInput p i (fuel m)).trans (framed i (payAll r b))

def Closed : T n → Prop
  | .sym _ => True
  | .var _ => False
  | .app a b => Closed a ∧ Closed b

def printer (m : Nat) (s : T n) := ♯emit ⋄ fuel m ⋄ s
def cellOf (a s : T n) := ♯cell ⋄ a ⋄ s

theorem joinCells (p : Program n) (m : Nat) (a b s : T n) :
    Path p (printer m (cellOf b (cellOf a s)))
      (printer (m+1) (cellOf (a ⋄ b) s)) := by
  have r : Path p (cellOf b (cellOf a s) ⋄ ♯merge) (cellOf (a ⋄ b) s) :=
    .cons .pop (.cons .join1 (.cons .pop (.single .join2)))
  exact .cons .build (pair .refl r)

theorem buildTree (p : Program n) (t : T n) (h : Closed t) (m : Nat) (s : T n) :
    ∃ k, Path p (printer m s) (printer k (cellOf t s)) := by
  induction t generalizing m s with
  | var => cases h
  | sym a => exact ⟨m+1,.single (.print a)⟩
  | app a b l r =>
    obtain ⟨j,hj⟩ := l h.1 m s
    obtain ⟨k,hk⟩ := r h.2 j (cellOf a s)
    exact ⟨k+1,hj.trans (hk.trans (joinCells p k a b s))⟩

def start (n : Nat) : T n := printer 0 ♯Key.unit
def guard (n i : Nat) : T n := ♯box ⋄ wrap i ♯Key.unit

theorem generate (h : Productive p i) (t : T n) (c : Closed t) :
    Path p (start n) (guard n i ⋄ t) := by
  obtain ⟨k,r⟩ := buildTree p t c 0 ♯Key.unit
  have endStack : Path p (cellOf t ♯Key.unit ⋄ ♯top) t := .cons .pop (.single .first)
  exact r.trans (.cons .finish (pair (pair .refl (paid h k)) endStack))

end Signal
