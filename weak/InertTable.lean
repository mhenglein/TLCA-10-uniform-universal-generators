import Inert

/-! Link the auxiliary reduction of Inert to a literal four-symbol
    instance of the presentation with competing right sides. -/
namespace Presentation.Choice.Four
open WeakCL T
variable {α : Type} {ds : List T} {x y : T}

def Z := T.var 0

def put : T → Tree 4 α
  | .K => .sym 0
  | .S => .sym 1
  | .I => .sym 2
  | .var _ => .sym 3
  | .app f a => put f ◇ put a

def head : Fin 4 → T :=
  Fin.cases K (Fin.cases S (Fin.cases I (fun _ => Z)))

def view : Term 4 → T
  | .sym j => head j
  | .param j => .var (j+1)
  | .app f a => view f ⬝ view a

theorem view_put (c : x.Closed true) : view (put x) = x := by
  induction x with
  | K | S | I => rfl
  | var => cases c
  | app _ _ l r => simp only [put,view,l c.1,r c.2]

theorem put_closed (x : T) : (put x : Term 4).Closed := by
  induction x with
  | app _ _ l r => exact ⟨l,r⟩
  | _ => trivial

theorem put_view (t : Term 4) (c : t.Closed) : put (view t) = t := by
  induction t with
  | param => cases c
  | app _ _ l r => simp only [view,put,l c.1,r c.2]
  | sym j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k =>
          have e : k = 0 := Subsingleton.elim ..
          cases e
          rfl

theorem subst_put (σ : α → Term 4) (x : T) : subst σ (put x) = put x := by
  induction x with
  | app _ _ l r => simp only [put,subst,l,r]
  | _ => rfl

def arity : Fin 4 → Nat :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 1 (fun _ => 0)))

def kBody : Tree 4 (Fin 2) := .param 1
def sBody : Tree 4 (Fin 3) := (.param 2 ◇ .param 0) ◇ (.param 1 ◇ .param 0)
def iBody : Tree 4 (Fin 1) := .param 0

def bodies (ds : List T) : (j : Fin 4) → List (Tree 4 (Fin (arity j))) :=
  Fin.cases [kBody] (Fin.cases [sBody]
    (Fin.cases [iBody] (fun _ => ds.map put)))

def table (ds : List T) : System 4 := ⟨arity,bodies ds⟩

theorem putStep (e : Inert.Step ds x y) : Step (table ds) (put x) (put y) := by
  induction e with
  | @k a b =>
    let σ : Fin 2 → Term 4 := Fin.cases (put b) (fun _ => put a)
    exact .fire (R := table ds) 0 σ (r := kBody) (by exact List.Mem.head _)
  | @s a b c =>
    let σ : Fin 3 → Term 4 := Fin.cases (put c) (Fin.cases (put b) (fun _ => put a))
    exact .fire (R := table ds) 1 σ (r := sBody)
      (by exact List.Mem.head _)
  | @i a =>
    exact .fire (R := table ds) 2 (fun _ => put a) (r := iBody) (by exact List.Mem.head _)
  | @pick d m =>
    rw [← subst_put (α := Fin 0) Fin.elim0 d]
    exact .fire (R := table ds) 3 Fin.elim0 (r := put d) (List.mem_map.mpr ⟨d,m,rfl⟩)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem putPath (p : Inert.Path ds x y) : Path (table ds) (put x) (put y) :=
  p.map put (fun e => putStep e)

theorem viewStep {t u : Term 4} (pure : ∀ d ∈ ds, d.Closed true)
    (e : Step (table ds) t u) : Inert.Step ds (view t) (view u) := by
  induction e with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | @fire j xs r h =>
    cases j using Fin.cases with
    | zero =>
      have eq : r = kBody := List.mem_singleton.mp h
      cases eq
      exact .k
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have eq : r = sBody := List.mem_singleton.mp h
        cases eq
        exact .s
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          have eq : r = iBody := List.mem_singleton.mp h
          cases eq
          exact .i
        | succ j =>
          have eq : j = 0 := Subsingleton.elim ..
          cases eq
          change r ∈ ds.map put at h
          obtain ⟨d,m,rfl⟩ := List.mem_map.mp h
          rw [subst_put,view_put (pure d m)]
          exact .pick m

theorem viewPath {t u : Term 4} (pure : ∀ d ∈ ds, d.Closed true)
    (p : Path (table ds) t u) : Inert.Path ds (view t) (view u) :=
  p.map view (fun e => viewStep pure e)



private theorem both (p : Inert.Path ds x y) {a b : T} (q : Inert.Path ds a b) :
    Inert.Path ds (x ⬝ a) (y ⬝ b) :=
  (p.map (· ⬝ a) (fun e => .left e)).trans (q.map (y ⬝ ·) (fun e => .right e))

def atK : Pattern 4 → T
  | .fixed t => view t
  | .hole => K
  | .app p q => atK p ⬝ atK q

private theorem allK (p : Pattern 4) (i : Nat) :
    Inert.Path ds (view (p.fill (put (marker i)))) (atK p) := by
  induction p with
  | fixed => exact .refl
  | hole =>
    change Inert.Path ds (view (put (marker i))) K
    rw [view_put (marker_closed true i)]
    exact .single .k
  | app _ _ l r => exact both l r

/-- Retaining one occurrence does not change the tree after collapse. -/
theorem oneMarkerAtK (ds : List T) (p : Pattern 4) (h : p.uses) :
    ∃ C : Ctx, C.plug K = atK p ∧
      ∀ i, Inert.Path ds (view (p.fill (put (marker i)))) (C.plug (marker i)) := by
  induction p with
  | fixed => cases h
  | hole =>
    refine ⟨.hole,rfl,fun i => ?_⟩
    change Inert.Path ds (view (put (marker i))) (marker i)
    rw [view_put (marker_closed true i)]
    exact .refl
  | app p q l r =>
    rcases h with h|h
    · obtain ⟨C,e,g⟩ := l h
      exact ⟨.left C (atK q),congrArg (· ⬝ atK q) e,fun i => both (g i) (allK q i)⟩
    · obtain ⟨C,e,g⟩ := r h
      exact ⟨.right (atK p) C,congrArg (atK p ⬝ ·) e,fun i => both (allK p i) (g i)⟩

theorem oneMarker (ds : List T) (p : Pattern 4) (h : p.uses) :
    ∃ C : Ctx, ∀ i, Inert.Path ds (view (p.fill (put (marker i)))) (C.plug (marker i)) := by
  obtain ⟨C,_,g⟩ := oneMarkerAtK ds p h
  exact ⟨C,g⟩

theorem impossible (safe : Inert.Safe ds) (s : Bool) : ¬ Admits (table ds) s := by
  rintro ⟨a,p,u,_,g⟩
  obtain ⟨C,h⟩ := oneMarker ds p ((uses p).mpr u)
  obtain ⟨N,b⟩ := Inert.markerBound safe (view a) C
  have r := viewPath (fun d m => (safe d m).1) (g _ (put_closed (marker N)))
  exact Nat.lt_irrefl N (b N (r.trans (h N)))

end Presentation.Choice.Four
