import Uniform.SK
import Statman.Consequences

/- A branching version of Peng's erasing cycle. We use his syntax, β library
and bracket abstraction. No generator, numeral evaluator or counter is imported. -/
namespace Branch
open Statman T Uniform

-- push v t c = c v t.  joiner p v b = b (λu t. p (u v) t).
def push := lam (lam (lam (var 0 ⬝ var 2 ⬝ var 1)))
def joiner := lam (lam (lam (var 0 ⬝ lam (lam
  (var 4 ⬝ (var 1 ⬝ var 3) ⬝ var 0)))))
def put (v s : T) := push ⬝ v ⬝ s
def join (s : T) := s ⬝ (joiner ⬝ push)

theorem readTop (a s c : T) : Red (put a s ⬝ c) (c ⬝ a ⬝ s) :=
  (apply₃ (var 0 ⬝ var 2 ⬝ var 1) a s c).red

theorem combine (a b s : T) (hb : b.Closed) :
    Red (join (put b (put a s))) (put (a ⬝ b) s) := by
  apply (readTop b (put a s) _).trans
  apply (apply₃ (var 0 ⬝ lam (lam (var 4 ⬝ (var 1 ⬝ var 3) ⬝ var 0)))
    push b (put a s)).red.trans
  apply (readTop a s _).trans
  apply ((Red.beta _ _).left s).trans
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, sub_var, up_succ, up_zero, ext_succ,
    ext_zero, hb.ren, hb.sub, ren_var]
  rw [show (a.ren Nat.succ).sub (ext s var) = a from inst_ren_succ a s]
  exact .refl

-- h takes a stack and a return value. Its three calls use the three next stacks.
def node (k p b h s r : T) :=
  h ⬝ (p ⬝ S ⬝ s) ⬝ (h ⬝ (p ⬝ K ⬝ s) ⬝
    (h ⬝ (s ⬝ (b ⬝ p)) ⬝ (k ⬝ r ⬝ (s ⬝ K))))
def grow (h : T) := lam (lam (node K push joiner h (var 1) (var 0)))
def body := var 0 ⬝ K ⬝ (var 4 ⬝ var 4 ⬝ var 3 ⬝ var 2 ⬝ var 1 ⬝
  lam (lam (node (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))))
def D := lam (lam (lam (lam (lam body))))
def F := D ⬝ D ⬝ K ⬝ push ⬝ joiner
def M := F ⬝ Z

theorem Fc : F.Closed := by
  have d : D.Closed := by simp [D, body, node, Closed, Scoped, S, K]
  exact (((d.app d).app K_closed).app (by simp [push, Closed, Scoped])).app
    (by simp [joiner, Closed, Scoped])

theorem unfoldF {h : T} (hc : h.Closed) :
    Red (F ⬝ h) (h ⬝ K ⬝ (F ⬝ grow h)) := by
  apply (apply₅ body D K push joiner h).red.trans
  simp only [body, node, sub_app, sub_lam, sub_var, up_succ, up_zero,
    ext_succ, ext_zero, hc.ren]
  exact .refl

theorem expand {h : T} (hc : h.Closed) (s r : T) :
    Red (grow h ⬝ s ⬝ r) (node K push joiner h s r) := by
  apply (apply₂ (node K push joiner h (var 1) (var 0)) s r).red.trans
  simp only [node, sub_app, hc.sub, sub_var, ext_succ, ext_zero]
  exact .refl

theorem skip {h : T} (e : Red h Z) (s r : T) : Red (h ⬝ s ⬝ r) r :=
  ((e.left s).left r).trans (apply₂ (var 0) s r).red

theorem clearThree {h : T} (e : Red h Z) (s r : T) :
    Red (node K push joiner h s r) (K ⬝ r ⬝ (s ⬝ K)) :=
  (skip e _ _).trans ((skip e _ _).trans (skip e _ _))

theorem reset {h : T} (e : Red h Z) : Red (grow h) Z :=
  Red.lam (Red.lam ((clearThree e (var 1) (var 0)).trans (K_two _ _)))

def Ready (h : T) := h.Closed ∧ Red h Z ∧ Red M (F ⬝ h)
theorem initial : Ready Z := ⟨Z_closed, .refl, .refl⟩

theorem advance {h : T} (a : Ready h) : Ready (grow h) := by
  have step : Red M (F ⬝ grow h) :=
    a.2.2.trans ((unfoldF a.1).trans (skip a.2.1 _ _))
  exact ⟨(step.closed (Fc.app Z_closed)).2, reset a.2.1, step⟩

def level : Nat → T
  | 0 => Z
  | n+1 => grow (level n)

theorem ready (n : Nat) : Ready (level n) := by
  induction n with
  | zero => exact initial
  | succ n a => exact advance a

-- Work backwards from a desired stack. At each level the term is fixed.
def Can (n : Nat) (s t : T) := ∀ r, Red (level n ⬝ s ⬝ r) (K ⬝ r ⬝ t)
variable {s u t : T} {n : Nat}

theorem back (d : Red s u) (f : Can n u t) : Can n s t :=
  fun r => ((d.right (level n)).left r).trans (f r)

theorem finish (n : Nat) (d : Red (s ⬝ K) t) : Can (n+1) s t :=
  fun r => (expand (ready n).1 s r).trans
    ((clearThree (ready n).2.1 s r).trans (d.right _))

theorem branch (f : Can n (put S s) t ∨ Can n (put K s) t ∨ Can n (join s) t) :
    Can (n+1) s t := by
  intro r
  apply (expand (ready n).1 s r).trans
  unfold node
  have bypass := skip (ready n).2.1
  rcases f with g | g | g
  · apply (g _).trans
    exact Red.left (Red.right ((bypass _ _).trans ((bypass _ _).trans (K_two _ _))) K) t
  · apply (bypass _ _).trans
    apply (g _).trans
    exact Red.left (Red.right ((bypass _ _).trans (K_two _ _)) K) t
  · apply (bypass _ _).trans
    apply (bypass _ _).trans
    apply (g _).trans
    exact ((K_two _ _).right K).left t

def size : SK → Nat
  | .s | .k => 1
  | .app p q => size p + size q + 1

theorem tree (w : SK) (f : Can n (put w.term s) t) : Can (n + size w) s t := by
  induction w generalizing s n with
  | s => exact branch (.inl f)
  | k => exact branch (.inr (.inl f))
  | app p q hp hq =>
    have next : Can (n+1) (put q.term (put p.term s)) t :=
      branch (.inr (.inr (back (combine p.term q.term s q.term_closed) f)))
    rw [size, show n + (size p + size q + 1) = n + 1 + size q + size p by omega]
    exact hp (hq next)

-- One shared intermediate term suffices for every SK tree up to a given size.
theorem sharedStage (w : SK) (d : Red w.term t) (le : size w < n) :
    Steps Beta (F ⬝ level n) (lam M ⬝ t) := by
  have g : Can n K t := by
    have emit := tree (s := K) w (finish (n - size w - 1)
      ((readTop _ _ _).trans ((K_two _ _).trans d)))
    rwa [show n - size w - 1 + 1 + size w = n by omega] at emit
  have a := ready n
  have m := Fc.app Z_closed
  have doneK : Red (K ⬝ M) (lam M) := by
    simpa only [M, m.ren] using K_one M
  apply red_iff_betaSteps.mp
  apply (unfoldF a.1).trans
  apply (g _).trans
  exact Red.left (((reset a.2.1).right F).right K |>.trans doneK) t

theorem output (ht : t.Closed) : Steps Beta M (lam M ⬝ t) := by
  have d := sharedStage (compile t) (compile_red ht) (Nat.lt_succ_self _)
  exact (red_iff_betaSteps.mp (ready _).2.2).trans d

theorem cycle : M.Closed ∧ ∀ n : T, n.Closed →
    Steps Beta M (lam M ⬝ n) ∧ Beta (lam M ⬝ n) M := by
  have mc : M.Closed := Fc.app Z_closed
  refine ⟨mc, fun n hn => ⟨output hn, ?_⟩⟩
  have e : Beta (lam M ⬝ n) (M.inst n) := .root
  rwa [mc.inst] at e

-- A target that must not be normalized.
example : Steps Beta M (lam M ⬝ (lam x ⬝ lam x)) :=
  output ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
#print axioms Branch.sharedStage
#print axioms Branch.cycle
end Branch
