import Gate
import WeakCL.Projection

/-! Head factorization for SKI with a choice at variable zero. The endpoint may
    still have a head redex. Only ordinary steps commute past arbitrary choices.
    The disjoint developments adapt WeakCL.Development and WeakCL.Projection. -/
namespace Terminal
open WeakCL T

inductive Tick (ds : List T) : T → T → Prop
  | k {a b} : Tick ds (K ⬝ a ⬝ b) a
  | s {a b c} : Tick ds (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : Tick ds (I ⬝ a) a
  | left {a b c} : Tick ds a b → Tick ds (a ⬝ c) (b ⬝ c)
  | pick {d} : d ∈ ds → Tick ds (.var 0) d

variable {ds : List T} {x y z : T}

theorem Tick.step (p : Tick ds x y) : Inert.Step ds x y := by
  induction p with
  | k => exact .k
  | s => exact .s
  | i => exact .i
  | left _ ih => exact .left ih
  | pick h => exact .pick h

theorem Tick.det (p : Tick ds x y) (h : Head x z) : y = z := by
  induction p generalizing z with
  | k =>
    cases h with
    | k => rfl
    | left e => cases e with | left e => cases e
  | s =>
    cases h with
    | s => rfl
    | left e => cases e with | left e => cases e with | left e => cases e
  | i =>
    cases h with
    | i => rfl
    | left e => cases e
  | left e ih =>
    cases h with
    | k => cases e with | left e => cases e
    | s => cases e with | left e => cases e with | left e => cases e
    | i => cases e
    | left f => rw [ih f]
  | pick => cases h

private inductive Round (ds : List T) : T → T → Prop
  | refl {x : T} : Round ds x x
  | app {a b x y : T} : Round ds a b → Round ds x y → Round ds (a ⬝ x) (b ⬝ y)
  | k {a b} : Round ds (K ⬝ a ⬝ b) a
  | s {a b c} : Round ds (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : Round ds (I ⬝ a) a
  | pick {d} : d ∈ ds → Round ds (.var 0) d

private theorem marked (e : Inert.Step ds x y) : Round ds x y := by
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i
  | left _ ih => exact .app ih .refl
  | right _ ih => exact .app .refl ih
  | pick h => exact .pick h

private theorem Round.path (d : Round ds x y) : Inert.Path ds x y := by
  induction d with
  | refl => exact .refl
  | app _ _ l r =>
    exact (l.map (· ⬝ _) (fun e => .left e)).trans (r.map (_ ⬝ ·) (fun e => .right e))
  | k => exact .single .k
  | s => exact .single .s
  | i => exact .single .i
  | pick h => exact .single (.pick h)

private theorem same {R : T → T → Prop} (x : T) (r : ∀ y, R y y) : Spine R x x := by
  induction x with
  | K => exact .atomK
  | S => exact .atomS
  | I => exact .atomI
  | var => exact .var
  | app _ _ ih _ => exact .app ih (r _)

/-- Fire marks on the head, retaining the others inside the spine arguments. -/
private theorem Round.expose (d : Round ds x y) :
    ∃ w, Star (Tick ds) x w ∧ Spine (Round ds) w y := by
  induction d with
  | refl => exact ⟨_, .refl, same _ (fun _ => .refl)⟩
  | app _ a ih _ =>
    obtain ⟨_, p, e⟩ := ih
    exact ⟨_, p.map (· ⬝ _) (fun f => .left f), .app e a⟩
  | k => exact ⟨_, .single .k, same _ (fun _ => .refl)⟩
  | s => exact ⟨_, .single .s, same _ (fun _ => .refl)⟩
  | i => exact ⟨_, .single .i, same _ (fun _ => .refl)⟩
  | pick h => exact ⟨_, .single (.pick h), same _ (fun _ => .refl)⟩

private theorem back (d : Spine (Round ds) x y) (h : Tick ds y z) :
    ∃ w, Tick ds x w ∧ Round ds w z := by
  induction h generalizing x with
  | k =>
    cases d with | app f _ =>
      cases f with | app g a =>
        cases g
        exact ⟨_, .k, a⟩
  | s =>
    cases d with | app f c =>
      cases f with | app g b =>
        cases g with | app r a =>
          cases r
          exact ⟨_, .s, .app (.app a c) (.app b c)⟩
  | i =>
    cases d with | app f a =>
      cases f
      exact ⟨_, .i, a⟩
  | left _ ih =>
    cases d with | app f a =>
      obtain ⟨_, g, u⟩ := ih f
      exact ⟨_, .left g, .app u a⟩
  | pick h =>
    cases d
    exact ⟨_, .pick h, .refl⟩

private theorem prepend (d : Round ds x y) (h : Star (Tick ds) y z) :
    ∃ u, Star (Tick ds) x u ∧ Spine (Round ds) u z := by
  induction h generalizing x with
  | refl => exact d.expose
  | cons e _ ih =>
    obtain ⟨_, p, r⟩ := d.expose
    obtain ⟨_, g, s⟩ := back r e
    obtain ⟨_, q, t⟩ := ih s
    exact ⟨_, p.trans (.cons g q), t⟩

private theorem finish (r : Spine (Round ds) x y) (s : Spine (Inert.Path ds) y z) :
    Spine (Inert.Path ds) x z := by
  induction r generalizing z with
  | app _ a ih =>
    cases s with | app f b => exact .app (ih f) (a.path.trans b)
  | _ => exact s

/-- Factor a path to its specified endpoint. A copied unchosen occurrence
    may take different alternatives in the two subsequent reductions. -/
theorem factor (p : Inert.Path ds x y) :
    ∃ z, Star (Tick ds) x z ∧ Spine (Inert.Path ds) z y := by
  induction p with
  | refl => exact ⟨_, .refl, same _ (fun _ => .refl)⟩
  | cons e _ ih =>
    obtain ⟨_, p, r⟩ := ih
    obtain ⟨_, q, s⟩ := prepend (marked e) p
    exact ⟨_, q, finish s r⟩

/-- Move one ordinary contraction across disjoint marks. If a marked S
    duplicates its third argument, the ordinary step may need two copies. -/
private theorem Round.cross (d : Round ds x y) (e : Step true x z) :
    ∃ w, Red y w ∧ Round ds z w := by
  induction e generalizing y with
  | k =>
    cases d with
    | refl => exact ⟨_, .single .k, .refl⟩
    | k => exact ⟨_, .refl, .refl⟩
    | app f _ =>
      cases f with
      | refl => exact ⟨_, .single .k, .refl⟩
      | app g a => cases g; exact ⟨_, .single .k, a⟩
  | s =>
    cases d with
    | refl => exact ⟨_, .single .s, .refl⟩
    | s => exact ⟨_, .refl, .refl⟩
    | app f c =>
      cases f with
      | refl => exact ⟨_, .single .s, .app (.app .refl c) (.app .refl c)⟩
      | app g b =>
        cases g with
        | refl => exact ⟨_, .single .s, .app (.app .refl c) (.app b c)⟩
        | app h a => cases h; exact ⟨_, .single .s, .app (.app a c) (.app b c)⟩
  | i =>
    cases d with
    | refl => exact ⟨_, .single (.i rfl), .refl⟩
    | i => exact ⟨_, .refl, .refl⟩
    | app f a => cases f; exact ⟨_, .single (.i rfl), a⟩
  | left e ih =>
    cases d with
    | refl => exact ⟨_, .single (.left e), .refl⟩
    | app f a =>
      obtain ⟨_, p, r⟩ := ih f
      exact ⟨_, p.left _, .app r a⟩
    | k =>
      cases e with
      | left e => cases e
      | right e => exact ⟨_, .single e, .k⟩
    | s =>
      cases e with
      | left e =>
        cases e with
        | left e => cases e
        | right e => exact ⟨_, .single (.left (.left e)), .s⟩
      | right e => exact ⟨_, .single (.right (.left e)), .s⟩
    | i => cases e
  | right e ih =>
    cases d with
    | refl => exact ⟨_, .single (.right e), .refl⟩
    | app f a =>
      obtain ⟨_, p, r⟩ := ih a
      exact ⟨_, p.right _, .app f r⟩
    | k => exact ⟨_, .refl, .k⟩
    | s => exact ⟨_, .cons (.left (.right e)) (.single (.right (.right e))), .s⟩
    | i => exact ⟨_, .single e, .i⟩

private theorem Round.strip (d : Round ds x y) (p : Red x z) :
    ∃ w, Red y w ∧ Round ds z w := by
  induction p generalizing y with
  | refl => exact ⟨_, .refl, d⟩
  | cons e _ ih =>
    obtain ⟨_, r, a⟩ := d.cross e
    obtain ⟨_, s, b⟩ := ih a
    exact ⟨_, r.trans s, b⟩

/-- Treat variable zero as inert on the ordinary sides of the square.
    The two paths on the mixed sides need no confluence hypothesis. -/
theorem commute (p : Red x y) (q : Inert.Path ds x z) :
    ∃ w, Inert.Path ds y w ∧ Red z w := by
  induction q generalizing y with
  | refl => exact ⟨_, .refl, p⟩
  | cons e _ ih =>
    obtain ⟨_, r, d⟩ := (marked e).strip p
    obtain ⟨_, s, t⟩ := ih r
    exact ⟨_, d.path.trans s, t⟩

end Terminal
