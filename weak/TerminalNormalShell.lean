import TerminalNormalChain
import TerminalRaw

/-! Protect every fixed subterm and expose the branches only after the
    selector has received its argument. No equivalence of switched paths
    under conversion is used. -/
namespace Terminal.NormalInput
open WeakCL T

/-- A universally usable selector has a finite certificate. The argument
    in the certificate is the fresh variable 0 in ordinary reduction. -/
theorem certificate {m a : T} (hm : m.Closed true) (ha : a.Closed true) :
    (∀ x, Red (m ⬝ x) (x ⬝ a ⬝ reset)) ↔
      Red (m ⬝ .var 0) (.var 0 ⬝ a ⬝ reset) := by
  refine ⟨fun r => r _,fun r x => ?_⟩
  let ρ := fun (_ : Nat) => x
  have p : Red (sub ρ m ⬝ x) (x ⬝ sub ρ a ⬝ sub ρ reset) := sub_red ρ r
  rw [sub_closed ρ hm,sub_closed ρ ha,sub_closed ρ reset_closed] at p
  exact p

structure Delays (u a : T) : Prop where
  closed : u.Closed true
  normal : Normal u
  run : ∀ x, Red (u ⬝ x) a

variable {u v a b : T}

theorem Delays.const (h : a.Closed true) (n : Normal a) : Delays (K ⬝ a) a :=
  ⟨⟨trivial,h⟩,n.k,fun _ => .single .k⟩

theorem Delays.app (l : Delays u a) (r : Delays v b) : Delays (S ⬝ u ⬝ v) (a ⬝ b) :=
  ⟨⟨⟨trivial,l.closed⟩,r.closed⟩,normalS2 l.normal r.normal,
    fun x => .cons .s ((l.run x).app (r.run x))⟩

theorem Delays.thenRed (l : Delays u a) (r : Red a b) : Delays u b :=
  ⟨l.closed,l.normal,fun x => (l.run x).trans r⟩

def protect : T → T
  | .app f t => S ⬝ protect f ⬝ protect t
  | t => K ⬝ t

theorem protect_spec (t : T) (h : t.Closed true) : Delays (protect t) t := by
  induction t with
  | var => cases h
  | app _ _ l r => exact (l h.1).app (r h.2)
  | K => exact .const h normal_K
  | S | I => exact .const h (by intro _ e; cases e)

/-- Keep the external choice argument as the head, even for an open input. -/
def shell (u : T) := S ⬝ (S ⬝ I ⬝ u) ⬝ protect reset

theorem shell_normal (l : Delays u a) : Normal (shell u) :=
  normalS2 (normalS2 (by intro _ e; cases e) l.normal) (protect_spec reset reset_closed).normal

def selector (l : Delays u a) : Selector a where
  tree := shell u
  closed := ⟨⟨trivial,⟨trivial,rfl⟩,l.closed⟩,(protect_spec reset reset_closed).closed⟩
  run x := by
    have step : Red (S ⬝ I ⬝ u ⬝ x) (x ⬝ a) :=
      .cons .s ((show Red (I ⬝ x) x from .single (.i rfl)).app (l.run x))
    exact .cons .s (step.app ((protect_spec reset reset_closed).run x))

end Terminal.NormalInput
