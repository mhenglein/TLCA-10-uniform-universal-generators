import Choice

/-! Finite reduction certificates for any finite signature. The number
    at each step indexes the full list for the current term. -/
namespace Terminal.Cert
open Presentation
open Presentation.Choice (System)
variable {n : Nat} {R : System n} {x y : Term n}

/-- Match exactly d arguments. The last argument is slot zero. -/
def collect (j : Fin n) : (d : Nat) → Term n → Option (Fin d → Term n)
  | 0, .sym i => if i = j then some Fin.elim0 else none
  | d+1, .app a b =>
    (collect j d a).map (fun xs => Fin.cases (motive := fun _ => Term n) b xs)
  | _, _ => none

theorem collect_apply (j : Fin n) {d : Nat} (xs : Fin d → Term n) :
    collect j d (applyAll Tree.app (.sym j) xs) = some xs := by
  induction d with
  | zero =>
    rw [applyAll,collect,ite_eq_left rfl]
    exact congrArg some (funext (fun i => Fin.elim0 i))
  | succ d ih =>
    rw [applyAll,collect,ih,Option.map_some]
    apply congrArg some
    funext i
    cases i using Fin.cases <;> rfl

theorem of_collect {j : Fin n} {d : Nat} {xs : Fin d → Term n}
    (h : collect j d x = some xs) : x = applyAll Tree.app (.sym j) xs := by
  induction d generalizing x with
  | zero =>
    cases x with
    | sym i =>
      rw [collect] at h
      split at h
      · subst i; rfl
      · cases h
    | app | param => cases h
  | succ d ih =>
    cases x with
    | app a b =>
      rw [collect] at h
      obtain ⟨ys,g,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih g]
      rfl
    | sym | param => cases h

def atHead (R : System n) (x : Term n) (j : Fin n) : List (Term n) :=
  match collect j (R.arity j) x with
  | none => []
  | some xs => (R.bodies j).map (subst xs)

def roots (R : System n) (x : Term n) : List (Term n) :=
  (List.finRange n).flatMap (atHead R x)

private theorem of_root (h : y ∈ roots R x) : Choice.Step R x y := by
  obtain ⟨j,_,g⟩ := List.mem_flatMap.mp h
  unfold atHead at g
  split at g
  · cases g
  · rename_i xs e
    obtain ⟨r,a,rfl⟩ := List.mem_map.mp g
    rw [of_collect e]
    exact .fire j xs a

/-- Root, then function, then argument. Keep duplicate entries. -/
def next (R : System n) (x : Term n) : List (Term n) :=
  roots R x ++ match x with
    | .app a b => (next R a).map (· ◇ b) ++ (next R b).map (a ◇ ·)
    | _ => []

private theorem of_next (h : y ∈ next R x) : Choice.Step R x y := by
  induction x generalizing y with
  | sym | param =>
    rw [next.eq_def,List.mem_append] at h
    exact h.elim of_root (by intro g; cases g)
  | app a b l r =>
    rw [next.eq_def,List.mem_append] at h
    rcases h with g|g
    · exact of_root g
    rcases List.mem_append.mp g with u|u
    · obtain ⟨_,h',rfl⟩ := List.mem_map.mp u
      exact .left (l h')
    · obtain ⟨_,h',rfl⟩ := List.mem_map.mp u
      exact .right (r h')

theorem next_iff : y ∈ next R x ↔ Choice.Step R x y := by
  refine ⟨of_next,?_⟩
  intro h
  induction h with
  | @fire j xs r g =>
    rw [next.eq_def]
    apply List.mem_append.mpr
    left
    refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,?_⟩
    unfold atHead
    rw [collect_apply]
    exact List.mem_map.mpr ⟨r,g,rfl⟩
  | left _ ih =>
    rw [next.eq_def]
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))))
  | right _ ih =>
    rw [next.eq_def]
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))))

def replay (R : System n) (x : Term n) : List Nat → Option (Term n)
  | [] => some x
  | i :: r =>
    match (next R x)[i]? with
    | none => none
    | some u => replay R u r

theorem replay_sound {r : List Nat} (h : replay R x r = some y) : Choice.Path R x y := by
  induction r generalizing x with
  | nil => cases h; exact .refl
  | cons i r ih =>
    rw [replay] at h
    split at h
    · cases h
    · rename_i u e
      exact .cons (next_iff.mp (List.mem_iff_getElem?.mpr ⟨i,e⟩)) (ih h)

theorem replay_iff : (∃ r, replay R x r = some y) ↔ Choice.Path R x y := by
  refine ⟨fun ⟨_,e⟩ => replay_sound e,?_⟩
  intro h
  induction h with
  | refl => exact ⟨[],rfl⟩
  | cons e _ ih =>
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp (next_iff.mpr e)
    obtain ⟨r,h⟩ := ih
    exact ⟨i :: r,by rw [replay,g]; exact h⟩

end Terminal.Cert
