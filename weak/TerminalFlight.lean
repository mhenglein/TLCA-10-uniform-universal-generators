import TerminalFinish

/-! A head segment has finite length even when it is a proper prefix.
    An exterior list of arguments does not move before it is consumed. -/
namespace Terminal
open WeakCL T

inductive Flight (p : Plan) : Nat → T → T → Prop
  | stop {x t} : Along p x t → Flight p 0 x t
  | more {x y t n} : Tick (choices p) x y → Flight p n y t → Flight p (n+1) x t

abbrev Stack (p : Plan) (P : T → Prop) := List {a : T × T // Dec p P a.1 a.2}

variable {p : Plan} {P : T → Prop} {x y z u v a b c t : T} {n : Nat}

theorem flight_of_walk (r : Walk p x t) : ∃ n, Flight p n x t := by
  obtain ⟨_,f,d⟩ := factor r
  clear r
  induction f with
  | refl => exact ⟨0,.stop d⟩
  | cons e _ ih =>
    obtain ⟨_,h⟩ := ih d
    exact ⟨_,.more e h⟩

theorem Flight.walk (r : Flight p n x t) : Walk p x t := by
  induction r with
  | stop d => exact alongWalk d
  | more e _ ih => exact .cons e.step ih

def loopA (w : Stack p P) (x : T) := w.foldl (fun t a => t ⬝ a.val.1) x
def loopB (w : Stack p P) (y : T) := w.foldl (fun t a => t ⬝ a.val.2) y

variable {w : Stack p P}

theorem onStack (w : Stack p P) (d : Dec p P x y) : Dec p P (loopA w x) (loopB w y) := by
  induction w generalizing x y with
  | nil => exact d
  | cons a _ ih => exact ih (.app d a.property)

theorem stackRed (w : Stack p P) (r : Red x y) : Red (loopB w x) (loopB w y) := by
  induction w generalizing x y with
  | nil => exact r
  | cons a _ ih => exact ih (r.left a.val.2)

theorem stackSlots (h : Slots P (loopB w y)) : Slots P y := by
  induction w generalizing y with
  | nil => exact h
  | cons a _ ih => exact (ih (y := y ⬝ a.val.2) h).1

theorem stackHead (w : Stack p P) (h : Head x y) : Head (loopA w x) (loopA w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (.left (c := a.val.1) h)

theorem stackFinish {x' : T} (d : Along p (loopA w x) t)
    (f : ∀ u, Along p x u → Finish p P x' y u) :
    Finish p P (loopA w x') (loopB w y) t := by
  induction w generalizing x x' y with
  | nil => exact f t d
  | cons a _ ih =>
    apply ih (x := x ⬝ a.val.1) (x' := x' ⬝ a.val.1) (y := y ⬝ a.val.2) d
    intro u r
    cases r with
    | app l q => exact .app (f _ l) a.property q

/-- Upon encountering a completed call continue on a strictly shorter
    segment. The other outcome is a split at the present observation. -/
def Advance (p : Plan) (P : T → Prop) (n : Nat) (y t : T) :=
  ∃ a b, Red y b ∧ (Finish p P a b t ∨
    ∃ m, m < n ∧ Dec p P a b ∧ Flight p m a t)

theorem advanceStep (w : Stack p P) (e : Head x u) (r : Red y v)
    (d : Dec p P u v) (f : Flight p n (loopA w x) t)
    (halt : ∀ q, Along p x q → Finish p P x y q) :
    Advance p P n (loopB w y) t := by
  cases f with
  | stop g => exact ⟨_,_,.refl,.inl (stackFinish g halt)⟩
  | more a b =>
    cases a.det (stackHead w e)
    exact ⟨_,_,stackRed w r,.inr ⟨_,Nat.lt_succ_self _,onStack w d,b⟩⟩

/-- One can stop part way through a prescribed ordinary path. Until then
    each step is forced. F is an arbitrary fixed list of exterior operands. -/
theorem race {F : T → T} (ρ : Nat → T)
    (lift : ∀ ⦃a b⦄, Head a b → Head (F a) (F b))
    (path : Heads x y) (e : Flight p n (F (sub ρ x)) t) :
    (∃ m, m ≤ n ∧ Flight p m (F (sub ρ y)) t) ∨
    ∃ a b, Heads x (a ⬝ b) ∧ Along p (F (sub ρ (a ⬝ b))) t := by
  induction path generalizing n with
  | refl => exact .inl ⟨n,Nat.le_refl _,e⟩
  | cons r _ ih =>
    cases e with
    | stop h =>
      right
      cases r <;> exact ⟨_,_,.refl,h⟩
    | more s g =>
      cases s.det (lift (sub_head ρ r))
      rcases ih g with ⟨_,l,f⟩|⟨_,_,u,v⟩
      · exact .inl ⟨_,Nat.le.step l,f⟩
      · exact .inr ⟨_,_,.cons r u,v⟩

variable {ρ σ : Nat → T}

theorem cutTemplate (h : ∀ i, Dec p P (ρ i) (σ i))
    (r : Heads x (a ⬝ b)) (l : Along p (sub ρ (a ⬝ b)) t) : Cut p P (sub σ x) t := by
  change Along p (sub ρ a ⬝ sub ρ b) t at l
  cases l with
  | app f q =>
    exact .app (heads_red (sub_heads σ r)) (Dec.template h _) (Dec.template h _) (alongWalk f) q

theorem partialCut (h : ∀ i, Dec p P (ρ i) (σ i))
    (r : Heads x (S ⬝ a ⬝ b)) (e : Flight p n (sub ρ x) t) : Cut p P (sub σ x) t := by
  rcases race (F := id) ρ (fun _ _ l => l) r e with ⟨_,_,u⟩ | ⟨_,_,g,w⟩
  · change Flight p _ (S ⬝ sub ρ a ⬝ sub ρ b) t at u
    cases u with
    | stop w => exact cutTemplate h r w
    | more h _ => cases h with | left h => cases h with | left h => cases h
  · exact cutTemplate h g w

end Terminal
