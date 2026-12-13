import Branch
import Uniform

/- Compare the alternative witness with Peng's original definitions. -/
namespace Branch
open Statman T Uniform

theorem count : redexes M = 1 := by decide

theorem restart : Red M.dev M := by
  have f : Red M.dev (Z ⬝ K ⬝ (F ⬝ grow Z)) := by
    change Red ((lam (lam (lam (lam body)))).inst D ⬝ K ⬝ push ⬝ joiner ⬝ Z) _
    apply (((Red.beta _ _).left push).left joiner |>.left Z).trans
    apply (((Red.beta _ _).left joiner).left Z).trans
    apply ((Red.beta _ _).left Z).trans
    apply (Red.beta _ _).trans
    exact .refl
  exact f.trans ((skip (h := Z) .refl _ _).trans ((reset (h := Z) .refl).right F))

theorem recurrent {u : T} (h : Steps Beta M u) : Steps Beta u M :=
  red_iff_betaSteps.mp (recurrent_of_dev restart .refl (red_iff_betaSteps.mpr h))

theorem both :
    ∃ (m : T) (c : Ctx), m.Closed ∧ c ≠ .hole ∧ redexes m = 1 ∧
    (∀ u, Steps Beta m u → Steps Beta u m) ∧
    ∀ n : T, n.Closed →
      (Steps Beta m (c.plug n) ∧ Beta (c.plug n) m) ∧
      (Steps BetaEta m (c.plug n) ∧ BetaEta (c.plug n) m) := by
  refine ⟨M, outputContext M, cycle.1, outputContext_proper _, count,
    fun _ => recurrent, fun n hn => ?_⟩
  obtain ⟨e,d⟩ := cycle.2 n hn
  exact ⟨⟨e,d⟩, ⟨e.map id (fun h => .beta h), .beta d⟩⟩

#print axioms Branch.both
end Branch
