import Delay

namespace Presentation.Choice.Delay
open WeakCL Four Splice Response

/-- A chosen branch has an ordinary path to the pure term t. Replacing
    Z by t while keeping the entire argument list literally unchanged
    requires a first argument exactly in the applied system. -/
theorem pendingChoice {m d : T} {t : U} (e : d ∈ alternatives m)
    (q : Red d (view t)) (h : Pure t) (xs : List U) :
    Path (gate m) (spine z xs) (spine t xs) ∧
    (Path (Unary.system m) (spine z xs) (spine t xs) ↔ xs ≠ []) := by
  have g := ordinaryGate m q
  rw [put_view t (closed h)] at g
  refine ⟨tailPath (.cons (putStep (.pick e)) g) xs, ?_⟩
  cases xs with
  | nil =>
    refine ⟨fun p _ => ?_,fun a => (a rfl).elim⟩
    have eq : t = z := frozen m p
    subst t
    cases h
  | cons a rest =>
    exact ⟨fun _ eq => (nomatch eq),fun _ => tailPath (openBox e q h a) rest⟩

end Presentation.Choice.Delay
