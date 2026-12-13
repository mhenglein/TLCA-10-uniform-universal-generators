import UnaryChoice

/-! One choice can be replaced by a different identity implementation.
    Track the unused application even before the step that discards it. -/
namespace Inert.Shadow
open WeakCL T

variable {g x y z a b u v : T}

def rows (g : T) := [S ⬝ K ⬝ K, S ⬝ K ⬝ g]

def start (g : T) : T → T
  | .var 0 => S ⬝ K ⬝ g
  | .app a b => start g a ⬝ start g b
  | t => t

/-- The two occurrences of a copied argument can evolve independently. -/
inductive Rel (g : T) : T → T → Prop
  | k : Rel g K K
  | s : Rel g S S
  | i : Rel g I I
  | choice : Rel g (.var 0) (S ⬝ K ⬝ g)
  | param (n : Nat) : Rel g (.var (n+1)) (.var (n+1))
  | app {a b u v : T} : Rel g a u → Rel g b v → Rel g (a ⬝ b) (u ⬝ v)
  | ready : Rel g (S ⬝ K ⬝ K) (S ⬝ K ⬝ g)
  | used {a b u v : T} : Rel g a u → Rel g b v →
      Rel g (K ⬝ a ⬝ (K ⬝ b)) (K ⬝ u ⬝ (g ⬝ v))

theorem initial (g x : T) : Rel g x (start g x) := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var n => cases n with
    | zero => exact .choice
    | succ n => exact .param n
  | app _ _ l r => exact .app l r

theorem same (c : x.Closed true) : Rel g x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => cases c
  | app _ _ l r => exact .app (l c.1) (r c.2)

private theorem leftK (p : Rel g (K ⬝ a) z) : ∃ t, z = K ⬝ t ∧ Rel g a t := by
  cases p with
  | app l r => cases l; exact ⟨_,rfl,r⟩

private theorem fireS (p : Rel g (S ⬝ a ⬝ b) z) (q : Rel g x y) :
    ∃ t, Red (z ⬝ y) t ∧ Rel g (a ⬝ x ⬝ (b ⬝ x)) t := by
  cases p with
  | ready => exact ⟨_,.single .s,.used q q⟩
  | app f r =>
    cases f with
    | app l m =>
      cases l
      exact ⟨_,.single .s,.app (.app m q) (.app r q)⟩

private theorem underK (e : Step (rows g) (K ⬝ x) y) :
    ∃ t, y = K ⬝ t ∧ Step (rows g) x t := by
  cases e with
  | left e => cases e
  | right e => exact ⟨_,rfl,e⟩

private theorem readyNormal (e : Step (rows g) (S ⬝ K ⬝ K) y) : False := by
  cases e with
  | left e => cases e with
    | left e => cases e
    | right e => cases e
  | right e => cases e

theorem advance (c : g.Closed true) (p : Rel g x z) (e : Step (rows g) x y) :
    ∃ t, Red z t ∧ Rel g y t := by
  induction p generalizing y with
  | k | s | i | param => cases e
  | choice =>
    cases e with
    | pick m =>
      rcases List.mem_cons.mp m with h|h
      · subst_vars; exact ⟨_,.refl,.ready⟩
      · have h' := List.mem_singleton.mp h
        subst_vars
        exact ⟨_,.refl,.app (.app .s .k) (same c)⟩
  | ready => exact (readyNormal e).elim
  | app l r il ir =>
    cases e with
    | k =>
      obtain ⟨_,rfl,p⟩ := leftK l
      exact ⟨_,.single .k,p⟩
    | s => exact fireS l r
    | i => cases l; exact ⟨_,.single (.i rfl),r⟩
    | left e =>
      obtain ⟨_,h,p⟩ := il e
      exact ⟨_,h.left _,.app p r⟩
    | right e =>
      obtain ⟨_,h,p⟩ := ir e
      exact ⟨_,h.right _,.app l p⟩
  | used l r il ir =>
    cases e with
    | k => exact ⟨_,.single .k,l⟩
    | left e =>
      obtain ⟨_,rfl,d⟩ := underK e
      obtain ⟨_,h,p⟩ := il d
      exact ⟨_,(h.right _).left _,.used p r⟩
    | right e =>
      obtain ⟨_,rfl,d⟩ := underK e
      obtain ⟨_,h,p⟩ := ir d
      exact ⟨_,(h.right _).right _,.used l p⟩

theorem project (c : g.Closed true) (d : Path (rows g) x y) (p : Rel g x z) :
    ∃ t, Red z t ∧ Rel g y t := by
  induction d generalizing z with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,h,r⟩ := advance c p e
    obtain ⟨_,u,v⟩ := ih r
    exact ⟨_,h.trans u,v⟩

/-- What can appear when descending into a subtree of a related pair.
    The two extra forms occur on the way into an exceptional application. -/
inductive Part (g : T) : T → T → Prop
  | full {x y : T} : Rel g x y → Part g x y
  | extra : Part g K g
  | tail {x y : T} : Rel g x y → Part g (K ⬝ x) (g ⬝ y)

theorem Part.split (p : Part g (a ⬝ b) y) :
    ∃ u v, y = u ⬝ v ∧ Part g a u ∧ Part g b v := by
  cases p with
  | tail h => exact ⟨_,_,rfl,.extra,.full h⟩
  | full h =>
    cases h with
    | app f t => exact ⟨_,_,rfl,.full f,.full t⟩
    | ready => exact ⟨_,_,rfl,.full (.app .s .k),.extra⟩
    | used l r => exact ⟨_,_,rfl,.full (.app .k l),.tail r⟩

def options (g : T) : T → List T
  | .app a b => (options g a).flatMap fun u => (options g b).map (u ⬝ ·)
  | t => [t, g, S ⬝ K ⬝ g]

theorem Part.mem (p : Part g x y) : y ∈ options g x := by
  induction x generalizing y with
  | app a b l r =>
    obtain ⟨u,v,rfl,h,k⟩ := p.split
    exact List.mem_flatMap.mpr ⟨u,l h,List.mem_map.mpr ⟨v,r k,rfl⟩⟩
  | K =>
    cases p with
    | extra => simp [options]
    | full h => cases h; simp [options]
  | S | I | var =>
    cases p with
    | full h => cases h <;> simp [options]

def probe (i : Nat) := K ⬝ K ⬝ (I ⬝ payload i)

private theorem payloadFixed {i : Nat} (p : Rel g (payload i) y) : y = payload i := by
  induction i generalizing y with
  | zero => cases p; rfl
  | succ i ih =>
    obtain ⟨_,rfl,h⟩ := leftK p
    exact congrArg (K ⬝ ·) (ih h)

theorem protectedProbe {i : Nat} (p : Part g (probe i) y) : y = probe i := by
  cases p with
  | full h =>
    cases h with
    | app l r =>
      obtain ⟨_,rfl,hk⟩ := leftK l
      cases hk
      cases r with
      | app f t =>
        cases f
        rw [payloadFixed t]
        rfl

def contexts (g : T) : Ctx → List Ctx
  | .hole => [.hole]
  | .left C a => (contexts g C).flatMap fun D => (options g a).map (.left D ·)
  | .right a C => (contexts g C).flatMap fun D => (options g a).map (.right · D)

theorem preserve (C : Ctx) (i : Nat) (p : Part g (C.plug (probe i)) y) :
    ∃ D ∈ contexts g C, y = D.plug (probe i) := by
  induction C generalizing y with
  | hole => exact ⟨.hole,.head _,protectedProbe p⟩
  | left C a ih =>
    obtain ⟨_,v,rfl,l,r⟩ := p.split
    obtain ⟨D,d,rfl⟩ := ih l
    exact ⟨.left D v,List.mem_flatMap.mpr ⟨D,d,List.mem_map.mpr ⟨v,r.mem,rfl⟩⟩,rfl⟩
  | right a C ih =>
    obtain ⟨u,_,rfl,l,r⟩ := p.split
    obtain ⟨D,d,rfl⟩ := ih r
    exact ⟨.right u D,List.mem_flatMap.mpr ⟨D,d,List.mem_map.mpr ⟨u,l.mem,rfl⟩⟩,rfl⟩

theorem bounded (c : g.Closed true) (x : T) (C : Ctx) :
    Bdd fun i => Path (rows g) x (C.plug (probe i)) := by
  have h := Bdd.list (l := contexts g C)
    (p := fun D i => Red (start g x) (D.plug (marker i))) fun D _ => skiBound _ D
  apply h.mono
  intro i d
  obtain ⟨_,p,r⟩ := project c d (initial g x)
  obtain ⟨D,a,rfl⟩ := preserve C i (.full r)
  have m : Red (probe i) (marker i) := .single (.right (.i rfl))
  exact ⟨D,a,p.trans (m.plug D)⟩

end Inert.Shadow

namespace Presentation.Choice.Shadow
open WeakCL T Four Inert.Shadow

variable {ds : List T} {x y u v : T}

private theorem combine (h : Inert.Path ds x y) (k : Inert.Path ds u v) :
    Inert.Path ds (x ⬝ u) (y ⬝ v) :=
  (h.map (· ⬝ u) (fun e => .left e)).trans (k.map (y ⬝ ·) (fun e => .right e))

theorem oneProbe (ds : List T) (p : Pattern 4) (h : p.uses) :
    ∃ C : Ctx, ∀ i, Inert.Path ds (view (p.fill (put (probe i)))) (C.plug (probe i)) := by
  have untouched (i : Nat) : view (put (probe i)) = probe i :=
    view_put (x := probe i) ⟨⟨trivial,trivial⟩,rfl,payload_closed true i⟩
  have erase (q : Pattern 4) (i : Nat) :
      Inert.Path ds (view (q.fill (put (probe i)))) (atK q) := by
    induction q with
    | fixed => exact .refl
    | hole =>
      change Inert.Path ds (view (put (probe i))) K
      rw [untouched]
      exact .single .k
    | app _ _ l r => exact combine l r
  induction p with
  | fixed => cases h
  | hole =>
    refine ⟨.hole,fun i => ?_⟩
    change Inert.Path ds (view (put (probe i))) (probe i)
    rw [untouched]
    exact .refl
  | app p q l r =>
    rcases h with t|t
    · obtain ⟨C,g⟩ := l t
      exact ⟨.left C (atK q),fun i => combine (g i) (erase q i)⟩
    · obtain ⟨C,g⟩ := r t
      exact ⟨.right (atK p) C,fun i => combine (erase p i) (g i)⟩

theorem impossible (g : T) (c : g.Closed true) (s : Bool) :
    ¬ Admits (table [S ⬝ K ⬝ K, S ⬝ K ⬝ g]) s := by
  rintro ⟨x,p,u,_,all⟩
  have pure : ∀ d ∈ rows g, d.Closed true := by
    intro d h
    rcases List.mem_cons.mp h with l|r
    · subst d; exact ⟨⟨trivial,trivial⟩,trivial⟩
    · have e := List.mem_singleton.mp r
      subst d
      exact ⟨⟨trivial,trivial⟩,c⟩
  obtain ⟨C,f⟩ := oneProbe (rows g) p ((uses p).mpr u)
  obtain ⟨N,b⟩ := bounded c (view x) C
  exact Nat.lt_irrefl N (b N ((viewPath pure (all _ (put_closed (probe N)))).trans (f N)))

theorem switches (s : Bool) :
    ¬ Admits (gate (S ⬝ K)) s ∧ ¬ Admits (Unary.system (S ⬝ K)) s :=
  have h : ¬ Admits (gate (S ⬝ K)) s := impossible (K ⬝ I) ⟨trivial,rfl⟩ s
  ⟨h,fun a => h (Unary.included a)⟩

end Presentation.Choice.Shadow
