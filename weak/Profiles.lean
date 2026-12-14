import Pending

/-! Fix the output v. At each atom occurrence of a reached tree
    record one bit for each distinct subterm of v. These bits are
    used only for counting. They need not be computable. -/
namespace Observation
open WeakCL T

deriving instance DecidableEq for WeakCL.T

variable {v u x y a b c d : T}

def nodes : T → List T
  | a ⬝ b => (a ⬝ b) :: (nodes a ++ nodes b)
  | t => [t]

def parts (v : T) : List T := (nodes v).eraseDups

theorem listed (h : Part x v) : x ∈ parts v := by
  unfold parts
  apply List.mem_eraseDups.mpr
  suffices nodes x ⊆ nodes v by
    apply this
    cases x <;> exact List.mem_cons_self
  induction h with
  | same => exact List.Subset.refl _
  | left _ ih =>
    intro t m
    exact ih (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  | right _ ih =>
    intro t m
    exact ih (List.mem_cons_of_mem _ (List.mem_append_right _ m))

def leaves : T → Nat
  | a ⬝ b => leaves a + leaves b
  | _ => 1

def width (v u : T) := (parts v).length * leaves u

open Classical in
noncomputable def exits (v x : T) :=
  (parts v).map (fun t => decide (Red x t))

theorem exits_imp (e : exits v x = exits v y) (t : T) (p : Part t v) (g : Red x t) :
    Red y t := by
  classical
  have h := List.map_inj_left.mp e t (listed p)
  simpa only [decide_eq_true g, eq_comm (a := true), decide_eq_true_eq] using h

/-- Only this existence assertion about the selected exposure is used. -/
private noncomputable def chosen (x u : T) : T := by
  classical
  exact if h : Red x u then (Presentation.HeadBound.project h).choose else x

private theorem chosen_spec (r : Red x u) :
    Heads x (chosen x u) ∧ Spine Red (chosen x u) u := by
  unfold chosen
  rw [dite_eq_left r]
  exact (Presentation.HeadBound.project r).choose_spec

private theorem redHeads (r : Heads x y) : Red x y := by
  apply r.map id
  intro s t h
  change Step true s t
  induction h with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih

/-- Along the function spine keep the original x. At each argument
    choose a new exposure. Mismatched spines are never used. -/
private noncomputable def table (v : T) : T → T → T → List Bool
  | a ⬝ b, x, c ⬝ d => table v a x c ++ table v b d (chosen d b)
  | _, x, _ => exits v x

private theorem table_size (p : Spine Red a u) (v x : T) :
    (table v u x a).length = width v u := by
  induction u generalizing a x with
  | app f t l r =>
    cases p with
    | app p q =>
      rw [table,List.length_append,l p,r (chosen_spec q).2]
      exact (Nat.mul_add _ _ _).symm
  | _ => cases p <;> simp [table,exits,width,leaves]

private theorem compareTables (p : Spine Red a u) (q : Spine Red b u)
    (same : table v u x a = table v u y b) : exits v x = exits v y ∧ Le v a b := by
  induction u generalizing a b x y with
  | app f t l r =>
    cases p with
    | app p px =>
      cases q with
      | app q qy =>
        rw [table,table] at same
        obtain ⟨left,right⟩ := List.append_inj same
          ((table_size p v x).trans (table_size q v y).symm)
        obtain ⟨root,op⟩ := l p q left
        obtain ⟨hx,sx⟩ := chosen_spec px
        obtain ⟨hy,sy⟩ := chosen_spec qy
        obtain ⟨arg,cmp⟩ := r sx sy right
        exact ⟨root,op.app (replace hx (cmp.trans (.back (redHeads hy))) (exits_imp arg))⟩
  | _ =>
    cases p
    cases q
    exact ⟨same,Le.refl ..⟩

noncomputable def profile (v u x : T) := table v u x (chosen x u)

theorem profile_size (v : T) (r : Red x u) :
    (profile v u x).length = width v u :=
  table_size (chosen_spec r).2 v x

theorem transfer (p : Red x u) (q : Red y u)
    (same : profile v u x = profile v u y) : Le v x y := by
  obtain ⟨hx,sx⟩ := chosen_spec p
  obtain ⟨hy,sy⟩ := chosen_spec q
  obtain ⟨root,cmp⟩ := compareTables sx sy same
  exact replace hx (cmp.trans (.back (redHeads hy))) (exits_imp root)

theorem agree (p : Red x u) (q : Red y u)
    (same : profile v u x = profile v u y) {f} (c : Around f) :
    Red (f x) v ↔ Red (f y) v :=
  ⟨transfer p q same c,transfer q p same.symm c⟩

end Observation
