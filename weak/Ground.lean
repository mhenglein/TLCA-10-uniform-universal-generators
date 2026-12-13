import Signatures

/-! Uniform generators for nullary rules. The test follows the deterministic
    chain of symbol rewrites up to the first application. -/

namespace Presentation
open WeakCL Tree

variable {n : Nat} {R : Rules n} {x y a b u v : Term n} {i j : Fin n}

def Generates (R : Rules n) (x : Term n) : Prop :=
  ∀ t, t.Closed → Path R x t

theorem pairPath (p : Path R a u) (q : Path R b v) : Path R (a ◇ b) (u ◇ v) :=
  (p.map (· ◇ b) (fun e => .left e)).trans (q.map (u ◇ ·) (fun e => .right e))

theorem Generates.uniform (h : Generates R x) : Uniform R :=
  ⟨x,.hole,trivial,h⟩

/-- No closed target exists when there are no symbols. -/
theorem emptyUniform (S : Rules 0) : Uniform S := by
  refine ⟨.param 0,.app .hole .hole,.inl trivial,fun t c => False.elim ?_⟩
  induction t with
  | sym i => exact Fin.elim0 i
  | param => exact c
  | app _ _ ih _ => exact ih c.1

def Ground (R : Rules n) := ∀ j, R.arity j = 0

namespace Ground

/-- Only used when the domain of the substitution is empty. -/
def body (R : Rules n) (j : Fin n) : Term n := subst (fun _ => .param 0) (R.rhs j)

private theorem zeroCall (j : Fin n) (m : Nat) (h : m = 0) (xs : Fin m → Term n) :
    applyAll Tree.app (.sym j) xs = .sym j := by
  subst m
  rfl

theorem unfoldSym (g : Ground R) (j : Fin n) : Step R (.sym j) (body R j) := by
  have e := Step.fire (R := R) j (fun _ => .param 0)
  rwa [zeroCall _ _ (g j)] at e

private theorem casesStep (g : Ground R) (e : Step R x y) :
    match (generalizing := false) x with
    | .sym j => y = body R j
    | .param _ => False
    | .app f t => (∃ f', Step R f f' ∧ y = f' ◇ t) ∨
        (∃ t', Step R t t' ∧ y = f ◇ t') := by
  cases e with
  | fire j xs =>
    rw [zeroCall _ _ (g j)]
    have h : xs = fun _ => .param 0 := by
      funext k
      have := k.isLt
      have := g j
      omega
    rw [h]
    rfl
  | left e => exact .inl ⟨_,e,rfl⟩
  | right e => exact .inr ⟨_,e,rfl⟩

theorem splitApp (g : Ground R) (p : Path R (a ◇ b) y) :
    ∃ u v, y = u ◇ v ∧ Path R a u ∧ Path R b v := by
  generalize he : a ◇ b = t at p
  induction p generalizing a b with
  | refl => exact ⟨a,b,he.symm,.refl,.refl⟩
  | cons e _ ih =>
    subst_vars
    rcases casesStep g e with ⟨_,r,rfl⟩ | ⟨_,r,rfl⟩
    · obtain ⟨u,v,h,s,t⟩ := ih rfl
      exact ⟨u,v,h,.cons r s,t⟩
    · obtain ⟨u,v,h,s,t⟩ := ih rfl
      exact ⟨u,v,h,s,.cons r t⟩

/-- A stem lists the symbols at the root before the first split. -/
inductive Stem (R : Rules n) (u v : Term n) : Term n → List (Fin n) → Prop
  | fork : Stem R u v (u ◇ v) []
  | next {j l} : Stem R u v (body R j) l → Stem R u v (.sym j) (j :: l)

variable {l m : List (Fin n)}

theorem peel (g : Ground R) (p : Path R x (a ◇ b)) :
    ∃ u v l, Stem R u v x l ∧ Path R u a ∧ Path R v b := by
  generalize he : a ◇ b = t at p
  induction p with
  | refl => subst_vars; exact ⟨_,_,[],.fork,.refl,.refl⟩
  | @cons x y z e r ih =>
    cases x with
    | param => exact False.elim (casesStep g e)
    | sym j =>
      obtain ⟨u,v,l,h,s,t⟩ := ih he
      have d : y = body R j := casesStep g e
      exact ⟨u,v,j::l,.next (d ▸ h),s,t⟩
    | app f t =>
      obtain ⟨u,v,h,s,q⟩ := splitApp g (.cons e r)
      rw [← he] at h
      cases h
      exact ⟨_,_,[],.fork,s,q⟩

theorem Stem.unique (p : Stem R u v x l) (q : Stem R a b x m) :
    u = a ∧ v = b ∧ l = m := by
  induction p generalizing m with
  | fork => cases q; exact ⟨rfl,rfl,rfl⟩
  | next _ ih =>
    cases q with
    | next p =>
      obtain ⟨rfl,rfl,rfl⟩ := ih p
      exact ⟨rfl,rfl,rfl⟩

theorem Stem.project (s : Stem R u v x l) (g : Ground R) (p : Path R x (a ◇ b)) :
    Path R u a ∧ Path R v b := by
  obtain ⟨_,_,_,t,e,f⟩ := peel g p
  obtain ⟨rfl,rfl,rfl⟩ := s.unique t
  exact ⟨e,f⟩

theorem root (g : Ground R) (j : Fin n) (h : Uniform R) : ∃ x, Generates R x := by
  obtain ⟨x,p,use,gen⟩ := h
  induction p generalizing x with
  | fixed => exact False.elim use
  | hole => exact ⟨x,gen⟩
  | app p q l r =>
    obtain ⟨u,v,_,s,_,_⟩ := peel (a := p.fill (.sym j)) (b := q.fill (.sym j)) g
      (gen (.sym j) trivial)
    rcases use with h|h
    · exact l u h (fun t c => (s.project g (a := p.fill t) (b := q.fill t) (gen t c)).1)
    · exact r v h (fun t c => (s.project g (a := p.fill t) (b := q.fill t) (gen t c)).2)


theorem Stem.mem (s : Stem R u v x l) (g : Ground R) (p : Path R x (.sym j)) :
    j ∈ l := by
  induction s with
  | fork =>
    obtain ⟨_,_,h,_⟩ := splitApp g p
    cases h
  | @next i l _ ih =>
    cases p with
    | refl => exact List.mem_cons_self
    | @cons _ y _ e r =>
      have h : y = body R i := casesStep g e
      exact List.mem_cons_of_mem _ (ih (h ▸ r))

theorem Stem.suffix (s : Stem R u v x l) (h : j ∈ l) :
    ∃ m, Stem R u v (.sym j) m ∧ m.length ≤ l.length := by
  induction s with
  | fork => cases h
  | next t ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨_,.next t,Nat.le_refl _⟩
    · obtain ⟨m,w,f⟩ := ih e
      exact ⟨m,w,Nat.le.step f⟩

theorem Stem.nodup (s : Stem R u v x l) : l.Nodup := by
  induction s with
  | fork => exact .nil
  | @next j l t ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_,ih⟩
    obtain ⟨m,w,f⟩ := t.suffix h
    have e := (w.unique (.next t)).2.2
    simp [e] at f
    omega

private theorem leafSource (g : Ground R) (p : Path R x (.sym i)) :
    ∃ j, x = .sym j := by
  cases x with
  | sym j => exact ⟨j,rfl⟩
  | param =>
    cases p with
    | cons e _ => exact False.elim (casesStep g e)
  | app =>
    obtain ⟨_,_,e,_⟩ := splitApp g p
    cases e

/-- The first symbol on a complete stem cannot be reached from a later one. -/
private theorem returnToStart (s : Stem R u v (.sym j) l) (g : Ground R)
    (all : ∀ i, i ∈ l) (p : Path R x (.sym j)) : x = .sym j := by
  obtain ⟨i,rfl⟩ := leafSource g p
  cases s with
  | @next _ m t =>
    rcases List.mem_cons.mp (all i) with rfl|e
    · rfl
    · obtain ⟨_,w,_⟩ := t.suffix e
      obtain ⟨_,r,b⟩ := w.suffix (w.mem g p)
      have h := (r.unique (.next t)).2.2
      simp [h] at b
      omega

def Chain (R : Rules n) :=
  ∃ (j : Fin n) (l : List (Fin n)), Stem R (.sym j) (.sym j) (.sym j) l ∧ ∀ i, i ∈ l

theorem chain (g : Ground R) (i : Fin n) (h : Uniform R) : Chain R := by
  obtain ⟨x,gen⟩ := root g i h
  obtain ⟨j,rfl⟩ := leafSource g (gen (.sym i) trivial)
  obtain ⟨u,v,l,s,a,b⟩ := peel g (gen (.sym j ◇ .sym j) ⟨trivial,trivial⟩)
  have all (k : Fin n) := s.mem g (gen (.sym k) trivial)
  have f := returnToStart s g all a
  have t := returnToStart s g all b
  subst_vars
  exact ⟨j,l,s,all⟩

theorem Stem.reach (s : Stem R u v x l) (g : Ground R) :
    Path R x (u ◇ v) ∧ ∀ j ∈ l, Path R x (.sym j) := by
  induction s with
  | fork => exact ⟨.refl,fun _ m => nomatch m⟩
  | @next i m _ ih =>
    refine ⟨.cons (unfoldSym g i) ih.1,fun j h => ?_⟩
    rcases List.mem_cons.mp h with rfl|e
    · exact .refl
    · exact .cons (unfoldSym g i) (ih.2 j e)

theorem Chain.generate (h : Chain R) (g : Ground R) : ∃ j, Generates R (.sym j) := by
  obtain ⟨j,_,s,all⟩ := h
  obtain ⟨dup,hit⟩ := s.reach g
  refine ⟨j,fun t c => ?_⟩
  induction t with
  | param => exact False.elim c
  | sym i => exact hit i (all i)
  | app _ _ ih jh => exact dup.trans (pairPath (ih c.1) (jh c.2))

theorem uniform_iff (g : Ground R) : Uniform R ↔ n = 0 ∨ Chain R := by
  constructor
  · intro h
    by_cases e : n = 0
    · exact .inl e
    · exact .inr (chain g ⟨0,by omega⟩ h)
  · rintro (rfl|c)
    · exact emptyUniform R
    · obtain ⟨_,t⟩ := c.generate g
      exact t.uniform


/-- Walk at most n rule edges. Stop at the first application and check
    that it is precisely the required pair, with neither child reduced. -/
def walk (R : Rules n) (j : Fin n) : Nat → Term n → Option (List (Fin n))
  | k,x =>
    match x with
    | .param _ => none
    | .app (.sym a) (.sym b) => if a = j ∧ b = j then some [] else none
    | .app _ _ => none
    | .sym i =>
      match k with
      | 0 => none
      | k+1 => (walk R j k (body R i)).map (i :: ·)

theorem walk_sound {k} (h : walk R j k x = some l) :
    Stem R (.sym j) (.sym j) x l := by
  induction k generalizing x l with
  | zero =>
    unfold walk at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i e
    rcases e with ⟨rfl,rfl⟩
    cases h
    exact .fork
  | succ k ih =>
    unfold walk at h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i e
      rcases e with ⟨rfl,rfl⟩
      cases h
      exact .fork
    · rename_i i
      cases q : walk R j k (body R i) with
      | none => simp [q] at h
      | some m =>
        simp [q] at h
        subst l
        exact .next (ih q)

theorem Stem.walk_eq (s : Stem R (.sym j) (.sym j) x l) {k} (le : l.length ≤ k) :
    walk R j k x = some l := by
  induction s generalizing k with
  | fork => simp [walk]
  | next _ ih =>
    cases k with
    | zero => simp at le
    | succ k => simp [walk,ih (Nat.le_of_succ_le_succ le)]

def test (R : Rules n) : Bool :=
  (n == 0) || (List.finRange n).any fun j =>
    match walk R j n (.sym j) with
    | none => false
    | some l => (List.finRange n).all fun i => l.contains i

theorem test_iff (g : Ground R) : test R = true ↔ Uniform R := by
  rw [uniform_iff g]
  unfold test
  rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,_,h⟩
    cases e : walk R j n (.sym j) with
    | none => simp [e] at h
    | some l =>
      have a : ∀ i, i ∈ l := by simpa [e,List.all_eq_true] using h
      exact ⟨j,l,walk_sound e,a⟩
  · rintro ⟨j,l,s,h⟩
    have le : l.length ≤ n := by
      have d := s.nodup.length_le_of_subset (l₂ := List.finRange n)
        (fun _ _ => List.mem_finRange _)
      simpa using d
    exact ⟨j,List.mem_finRange _,by simp [s.walk_eq le,List.all_eq_true,h]⟩

end Ground
end Presentation
