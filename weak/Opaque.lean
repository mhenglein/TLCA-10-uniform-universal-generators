import Project

/-! A guard for a proof-only erasure. All definitions in this file
    refer solely to ordinary weak SKI. -/
namespace Shield
open WeakCL T

variable {a b c x y z u v : T} {k : Nat}

abbrev Idle (x : T) := ¬ ∃ y, Head x y
def Dark (x : T) := ¬ ∃ y, Red x y ∧ Idle y

theorem awake (h : Idle x) : ¬ Dark x := fun d => d ⟨_,.refl,h⟩

theorem idleLeft (h : Idle (x ⬝ a)) : Idle x := by
  rintro ⟨_,r⟩
  exact h ⟨_,.left r⟩

theorem idleRed (h : Idle x) (r : Red x y) : Idle y := by
  obtain ⟨_,p⟩ := RankProof.budget r
  clear r
  induction p with
  | refl => exact h
  | cons m _ ih =>
    apply ih
    obtain ⟨_,q,d⟩ := RankProof.expose m
    cases q with
    | cons e _ => exact False.elim (h ⟨_,e.head⟩)
    | refl =>
      rintro ⟨_,e⟩
      obtain ⟨_,f,_⟩ := d.flip.head e (fun _ _ _ _ a b => .app a b)
      exact h ⟨_,f⟩

theorem Dark.red (h : Dark x) (p : Red x y) : Dark y := by
  rintro ⟨_,r,e⟩
  exact h ⟨_,p.trans r,e⟩

theorem Dark.pre (h : Dark y) (p : Red x y) : Dark x := by
  rintro ⟨_,r,e⟩
  obtain ⟨_,u,v⟩ := p.join r
  exact h ⟨_,u,idleRed e v⟩

theorem notK : ¬ Dark K := awake (by rintro ⟨_,h⟩; cases h)
theorem notS : ¬ Dark S := awake (by rintro ⟨_,h⟩; cases h)
theorem notI : ¬ Dark I := awake (by rintro ⟨_,h⟩; cases h)
theorem notK1 : ¬ Dark (K ⬝ a) :=
  awake (by rintro ⟨_,h⟩; cases h with | left e => cases e)
theorem notS1 : ¬ Dark (S ⬝ a) :=
  awake (by rintro ⟨_,h⟩; cases h with | left e => cases e)
theorem notS2 : ¬ Dark (S ⬝ a ⬝ b) :=
  awake (by rintro ⟨_,h⟩; cases h with | left e => cases e with | left d => cases d)

theorem Dark.split (h : Dark x) (p : Red (x ⬝ a) y) :
    ∃ u v, y = u ⬝ v ∧ Red x u ∧ Red a v := by
  generalize he : x ⬝ a = t at p
  induction p generalizing x a with
  | refl => exact ⟨x,a,he.symm,.refl,.refl⟩
  | cons e _ ih =>
    subst_vars
    cases e with
    | k => exact False.elim (notK1 h)
    | s => exact False.elim (notS2 h)
    | i => exact False.elim (notI h)
    | left d =>
      obtain ⟨u,v,g,r,s⟩ := ih (h.red (.single d)) rfl
      exact ⟨u,v,g,.cons d r,s⟩
    | right d =>
      obtain ⟨u,v,g,r,s⟩ := ih h rfl
      exact ⟨u,v,g,r,.cons d s⟩

theorem Dark.app (h : Dark x) (a : T) : Dark (x ⬝ a) := by
  rintro ⟨_,p,e⟩
  obtain ⟨_,_,rfl,r,_⟩ := h.split p
  exact h ⟨_,r,idleLeft e⟩

def Tail : Nat → T → Prop
  | 0, x => Dark x
  | k+1, x => ∃ u v, Red x (u ⬝ v) ∧ Tail k u ∧ Dark v

theorem Tail.dark (h : Tail k x) : Dark x := by
  induction k generalizing x with
  | zero => exact h
  | succ _ ih =>
    obtain ⟨_,_,r,u,_⟩ := h
    exact ((ih u).app _).pre r

theorem Tail.red (h : Tail k x) (p : Red x y) : Tail k y := by
  induction k generalizing x y with
  | zero => exact (Tail.dark h).red p
  | succ _ ih =>
    obtain ⟨_,_,r,u,v⟩ := h
    obtain ⟨_,g,f⟩ := p.join r
    obtain ⟨_,_,rfl,s,t⟩ := u.dark.split f
    exact ⟨_,_,g,ih u s,v.red t⟩

theorem Tail.pre (h : Tail k y) (p : Red x y) : Tail k x := by
  cases k with
  | zero => exact h.dark.pre p
  | succ =>
    obtain ⟨_,_,r,u,v⟩ := h
    exact ⟨_,_,p.trans r,u,v⟩

theorem Tail.down (h : Tail (k+1) x) : Tail k x := by
  induction k generalizing x with
  | zero => exact h.dark
  | succ _ ih =>
    obtain ⟨_,_,r,u,v⟩ := h
    exact ⟨_,_,r,ih u,v⟩

def Cut (x a : T) := Tail 2 x ∧ Dark a

/-- Replace any number of guarded subterms simultaneously. -/
inductive Blur : T → T → Prop
  | same (x : T) : Blur x x
  | deep {x y : T} : Tail 2 x → Tail 2 y → Blur x y
  | app {x y a b : T} : Blur x y → Blur a b → Blur (x ⬝ a) (y ⬝ b)

theorem Blur.flip (p : Blur x y) : Blur y x := by
  induction p with
  | same => exact .same _
  | deep a b => exact .deep b a
  | app _ _ f g => exact .app f g

theorem Blur.split (p : Blur (x ⬝ a) y) (h : ¬ Dark (x ⬝ a)) :
    ∃ u v, y = u ⬝ v ∧ Blur x u ∧ Blur a v := by
  cases p with
  | same => exact ⟨_,_,rfl,.same _,.same _⟩
  | app e f => exact ⟨_,_,rfl,e,f⟩
  | deep e _ => exact False.elim (h e.dark)

theorem Blur.step (p : Blur x y) (e : Step true x u) :
    ∃ v, Red y v ∧ Blur u v := by
  induction e generalizing y with
  | left e ih =>
    cases p with
    | same => exact ⟨_,.single (.left e),.same _⟩
    | deep a b => exact ⟨_,.refl,.deep (a.red (.single (.left e))) b⟩
    | app f g =>
      obtain ⟨_,r,s⟩ := ih f
      exact ⟨_,r.left _,.app s g⟩
  | right e ih =>
    cases p with
    | same => exact ⟨_,.single (.right e),.same _⟩
    | deep a b => exact ⟨_,.refl,.deep (a.red (.single (.right e))) b⟩
    | app f g =>
      obtain ⟨_,r,s⟩ := ih g
      exact ⟨_,r.right _,.app f s⟩
  | k =>
    cases p with
    | same => exact ⟨_,.single .k,.same _⟩
    | deep a b => exact ⟨_,.refl,.deep (a.red (.single .k)) b⟩
    | app f _ =>
      obtain ⟨_,_,rfl,d,a⟩ := f.split notK1
      cases d with
      | same => exact ⟨_,.single .k,a⟩
      | deep h _ => exact False.elim (notK h.dark)
  | i =>
    cases p with
    | same => exact ⟨_,.single (.i rfl),.same _⟩
    | deep a b => exact ⟨_,.refl,.deep (a.red (.single (.i rfl))) b⟩
    | app d a =>
      cases d with
      | same => exact ⟨_,.single (.i rfl),a⟩
      | deep h _ => exact False.elim (notI h.dark)
  | s =>
    cases p with
    | same => exact ⟨_,.single .s,.same _⟩
    | deep a b => exact ⟨_,.refl,.deep (a.red (.single .s)) b⟩
    | app f c =>
      obtain ⟨_,_,rfl,d,b⟩ := f.split notS2
      obtain ⟨_,_,rfl,g,a⟩ := d.split notS1
      cases g with
      | same => exact ⟨_,.single .s,.app (.app a c) (.app b c)⟩
      | deep h _ => exact False.elim (notS h.dark)

theorem Blur.path (p : Blur x y) (r : Red x u) : ∃ v, Red y v ∧ Blur u v := by
  induction r generalizing y with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,b,g⟩ := p.step e
    obtain ⟨_,a,f⟩ := ih g
    exact ⟨_,b.trans a,f⟩


theorem Blur.idle (p : Blur x y) (s : Idle x) : Idle y := by
  have aux : Spine Blur x y := by
    induction p with
    | same t =>
      clear s
      induction t with
      | K => exact .atomK
      | S => exact .atomS
      | I => exact .atomI
      | var => exact .var
      | app _ _ ih _ => exact .app ih (.same _)
    | deep d _ => exact False.elim (awake s d.dark)
    | app _ h ih _ => exact .app (ih (idleLeft s)) h
  rintro ⟨_,e⟩
  obtain ⟨_,f,_⟩ := aux.flip.head e (fun _ _ _ _ a b => .app a b)
  exact s ⟨_,f⟩

theorem Blur.dark (p : Blur x y) (h : Dark x) : Dark y := by
  rintro ⟨_,r,e⟩
  obtain ⟨_,s,f⟩ := p.flip.path r
  exact h ⟨_,s,f.idle e⟩

theorem Tail.limit (h : Tail 2 x) (l : k ≤ 2) : Tail k x := by
  match k with
  | 0 => exact h.dark
  | 1 => exact h.down
  | 2 => exact h
  | _+3 => omega

theorem Blur.tail (p : Blur x y) (h : Tail k x) (l : k ≤ 2) : Tail k y := by
  induction k generalizing x y with
  | zero => exact p.dark h
  | succ k ih =>
    obtain ⟨u,v,r,a,b⟩ := h
    obtain ⟨_,s,d⟩ := p.path r
    cases d with
    | same => exact ⟨_,_,s,a,b⟩
    | deep _ e => exact (e.limit l).pre s
    | app f g => exact ⟨_,_,s,ih f a (by omega),g.dark b⟩

theorem Cut.blur (h : Cut x a) : Blur (x ⬝ a) x :=
  .deep ⟨x,a,.refl,h.1.down,h.2⟩ h.1

end Shield
