import TerminalFinish
import SpineSource

/-! The exit bound uses induction on the observation alone. Even when
    a record stops early with both inputs, its continuation reaches a
    proper subtree. No budget on its unobserved history is required. -/
namespace Terminal
open WeakCL T
open Interval (Exit)
open RankProof (covered)

variable {p : Plan} {P : T → Prop} {x y t u : T}

private theorem unrestricted (sim : Simulation p) (d : Dec p P x y) (w : Walk p x t) :
    ∃ a b, Red y b ∧ Finish p (fun _ => True) a b t := by
  apply sim _ trivial (d.mono (fun _ _ => trivial)) w
  intro _ b e f _
  clear e f
  induction b with
  | app _ _ ih _ => exact ⟨ih,trivial⟩
  | _ => trivial

private def exitAt (p : Plan) (n : Nat) (t : T) :=
  ∀ {P : T → Prop} {x y : T}, Dec p P x y → Walk p x t → Exit n y

private def tip (p : Plan) : T → T
  | .var j => image p j
  | t => t

private theorem extend (sim : Simulation p) (t : T) (n : Nat)
    (ih : ∀ u, Proper u t → exitAt p n u) :
    ∃ b, ∀ u, Inside u t → exitAt p b u := by
  obtain ⟨i,r⟩ := covered reset
  obtain ⟨j,o⟩ := covered resetOne
  obtain ⟨k,a⟩ := covered (tip p t)
  let m := max n (max i (max j k))
  have le : n ≤ m := Nat.le_max_left ..
  have er : Exit m reset := (Exit.ofMem r).mono (by unfold m; omega)
  have eo : Exit m resetOne := (Exit.ofMem o).mono (by unfold m; omega)
  have ea : Exit m (tip p t) := (Exit.ofMem a).mono (by unfold m; omega)
  have down : ∀ {u P x y}, Proper u t → Dec p P x y → Walk p x u → Exit m y :=
    fun {_ _ _ _} h d w => (ih _ h d w).mono le
  refine ⟨m+2,?_⟩
  intro u q P x y d w
  cases q with
  | left g => exact (down (.inl g) d w).mono (by omega)
  | right g => exact (down (.inr g) d w).mono (by omega)
  | here =>
    obtain ⟨_,_,e,f⟩ := unrestricted sim d w
    refine Exit.pre ?_ e
    cases f with
    | k | s | i | var => exact ea.mono (by omega)
    | app l g q =>
      have e1 := down (.inl .here) l.info.1 l.info.2
      have e2 := down (.inr .here) g q
      exact (e1.app e2).mono (by omega)
    | stop _ _ r _ _ =>
      cases r with
      | none => exact er.mono (by omega)
      | one => exact (eo.pre (reset_one _)).mono (by omega)
      | both g q e =>
        have ec := down e g q
        exact ((ec.app er).app (er.mono (Nat.le_succ _))).pre (reset_run _ _)

private theorem insideExits (sim : Simulation p) (t : T) :
    ∃ b, ∀ u, Inside u t → exitAt p b u := by
  induction t with
  | app f a l r =>
    obtain ⟨n,h⟩ := l
    obtain ⟨m,g⟩ := r
    apply extend sim _ (max n m)
    intro u q P x y d w
    rcases q with q|q
    · exact (h u q d w).mono (Nat.le_max_left ..)
    · exact (g u q d w).mono (Nat.le_max_right ..)
  | _ => exact extend sim _ 0 (fun _ e => False.elim e)

/-- The exit budget depends only on the fixed target and plan. -/
theorem exits (sim : Simulation p) (t : T) :
    ∃ b, ∀ {P : T → Prop} {x y : T}, Dec p P x y → Walk p x t → Exit b y := by
  obtain ⟨b,h⟩ := insideExits sim t
  exact ⟨b,h _ .here⟩

private theorem parts (h : Link (x ⬝ y)) : Link x ∧ Link y := by
  rcases h with e | ⟨n,e⟩
  · cases e
  cases n with
  | zero => cases e
  | succ n =>
    change x ⬝ y = K ⬝ payload n at e
    cases e
    exact ⟨.inl rfl,.inr ⟨n,rfl⟩⟩

private theorem insideLink (q : Inside u t) (l : Link t) : Link u := by
  induction q with
  | here => exact l
  | left _ ih => exact ih (parts l).1
  | right _ ih => exact ih (parts l).2

private theorem invisible {s : List Bool} (q : Visible p s t) (l : Link t) : False := by
  obtain ⟨_,h,v⟩ := q
  exact v.elim (fun r => no_link r (insideLink h l)) (fun r => no_link r (insideLink h l))

/-- A bare K and all the normal payloads survive projection literally. -/
theorem literal (sim : Simulation p) {P : T → Prop} {x y t : T}
    (d : Dec p P x y) (w : Walk p x t) (l : Link t) : Red y t := by
  induction t generalizing P x y with
  | app _ _ ihl ihr =>
    obtain ⟨_,_,e,f⟩ := unrestricted sim d w
    cases f with
    | app a b v =>
      exact e.trans ((ihl a.info.1 a.info.2 (parts l).1).app (ihr b v (parts l).2))
    | stop _ _ _ q => exact (invisible q l).elim
  | var =>
    rcases l with h|⟨n,h⟩
    · cases h
    · cases n <;> cases h
  | _ =>
    obtain ⟨_,_,e,f⟩ := unrestricted sim d w
    cases f with
    | stop _ _ _ q => exact (invisible q l).elim
    | _ => exact e

end Terminal
