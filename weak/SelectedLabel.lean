import ReadPath

/-! Label entire variable calls, including partial calls in function position.
The left tree has labels. The right tree retains the symbolic syntax. -/
namespace Selected
open WeakCL T Reading

inductive Label (f : Nat → T) : T → T → Prop where
  | k : Label f K K
  | s : Label f S S
  | id : Label f I I
  | mark {j t} : Call t → f j = t → Label f (.var j) t
  | app {a b x y} : Label f a x → Label f b y → Label f (a ⬝ b) (x ⬝ y)

variable {a b x y u v t : T} {i j : Nat} {f : Nat → T}

theorem reflectStep (h : Head x y) (p : Label f a x) :
    ∃ b, Head a b ∧ Label f b y := by
  induction h generalizing a with
  | k =>
    cases p with
    | mark c => exact (c.idle ⟨_,.k⟩).elim
    | app l _ =>
      cases l with
      | mark c => obtain ⟨_,e⟩ := c; cases e
      | app m d =>
        cases m with
        | mark c => obtain ⟨_,e⟩ := c; cases e
        | k => exact ⟨_,.k,d⟩
  | s =>
    cases p with
    | mark c => exact (c.idle ⟨_,.s⟩).elim
    | app l z =>
      cases l with
      | mark c => obtain ⟨_,e⟩ := c; cases e
      | app m d =>
        cases m with
        | mark c => obtain ⟨_,e⟩ := c; cases e
        | app n g =>
          cases n with
          | mark c => obtain ⟨_,e⟩ := c; cases e
          | s => exact ⟨_,.s,.app (.app g z) (.app d z)⟩
  | i =>
    cases p with
    | mark c => exact (c.idle ⟨_,.i⟩).elim
    | app l d =>
      cases l with
      | mark c => obtain ⟨_,e⟩ := c; cases e
      | id => exact ⟨_,.i,d⟩
  | left e ih =>
    cases p with
    | mark c => exact (c.idle ⟨_,.left e⟩).elim
    | app l r =>
      obtain ⟨_,h,m⟩ := ih l
      exact ⟨_,.left h,.app m r⟩

theorem reflectRun (h : Heads x y) (p : Label f a x) :
    ∃ b, Heads a b ∧ Label f b y := by
  induction h generalizing a with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,g,m⟩ := reflectStep e p
    obtain ⟨_,k,n⟩ := ih m
    exact ⟨_,.cons g k,n⟩

/-- A left prefix of an application, possibly the whole term. -/
inductive Part (p : T) : T → Prop where
  | here : Part p p
  | more {s w} : Part p s → Part p (s ⬝ w)

theorem fromLabel (p : Label f a x) (c : Call x) :
    ∃ j, tip a = .var j ∧ Part (f j) x := by
  induction p with
  | mark _ eq => exact ⟨_,rfl,eq.symm ▸ Part.here⟩
  | app _ _ ih =>
    obtain ⟨j,g,h⟩ := ih c
    exact ⟨j,g,.more h⟩
  | _ => obtain ⟨_,e⟩ := c; cases e

theorem fromSpine (p : Part t y) (s : Spine Red x y) :
    ∃ u, Part u x ∧ Spine Red u t := by
  induction p generalizing x with
  | here => exact ⟨_,.here,s⟩
  | more _ ih =>
    cases s with
    | app r =>
      obtain ⟨_,p,q⟩ := ih r
      exact ⟨_,.more p,q⟩

end Selected
