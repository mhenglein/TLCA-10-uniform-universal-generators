import SpliceStrict

/-! If an open term can answer with two different variables or two
    different spine lengths, the system can print every closed tree. -/
namespace Presentation.Choice.Response
open WeakCL Four Splice
abbrev U := Term 4
abbrev k : U := .sym 0
abbrev s : U := .sym 1
abbrev i : U := .sym 2
abbrev p (j : Nat) : U := .param j

/-- The three actual weak rules, including on open arguments. -/
structure Basis (R : System 4) : Prop where
  K (a b : U) : Path R (k ◇ a ◇ b) a
  S (a b c : U) : Path R (s ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  I (a : U) : Path R (i ◇ a) a

variable {R : System 4} {a b c t u : U} {j l : Nat} {xs ys : List U}

theorem gateBasis (m : T) : Basis (gate m) where
  K a b := .single (.fire (R := gate m) 0 (fun t => if t.val = 0 then b else a) (r := kBody) (.head _))
  S a b c := .single (.fire (R := gate m) 1
    (fun t => if t.val = 0 then c else if t.val = 1 then b else a) (r := sBody) (.head _))
  I a := .single (.fire (R := gate m) 2 (fun _ => a) (r := iBody) (.head _))

theorem unaryBasis (m : T) : Basis (Unary.system m) where
  K a b := .single (.fire (R := Unary.system m) 0 (fun t => if t.val = 0 then b else a) (r := kBody) (.head _))
  S a b c := .single (.fire (R := Unary.system m) 1
    (fun t => if t.val = 0 then c else if t.val = 1 then b else a) (r := sBody) (.head _))
  I a := .single (.fire (R := Unary.system m) 2 (fun _ => a) (r := iBody) (.head _))

/-- The argument list is ordered from the head outwards. -/
def spine : U → List U → U
  | f, [] => f
  | f, a :: rest => spine (f ◇ a) rest

def tower : Nat → U → U
  | 0, t => t
  | n+1, t => k ◇ tower n t

theorem tailPath (q : Path R a b) (us : List U) : Path R (spine a us) (spine b us) := by
  induction us generalizing a b with
  | nil => exact q
  | cons _ _ ih => exact ih (pair q .refl)

theorem append (a : U) (us vs : List U) :
    spine a (us ++ vs) = spine (spine a us) vs := by
  induction us generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem strip (B : Basis R) (us : List U) (t : U) :
    Path R (spine (tower us.length t) us) t := by
  induction us with
  | nil => exact .refl
  | cons _ rest ih =>
    exact (tailPath (B.K _ _) rest).trans ih

theorem feed (q : Path R t (spine (p j) xs)) (f : Nat → U) :
    Path R (subst f t) (spine (f j) (xs.map (subst f))) := by
  have go (l : List U) (u : U) : subst f (spine u l) = spine (subst f u) (l.map (subst f)) := by
    induction l generalizing u with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have h := specialize q f
  rw [go] at h
  exact h

def Fork (R : System 4) := ∃ x, Path R x (p 0) ∧ Path R x (p 1)

theorem diff (B : Basis R) (h : j ≠ l)
    (q : Path R t (spine (p j) xs)) (r : Path R t (spine (p l) ys)) : Fork R := by
  let f (n : Nat) := if n = j then tower xs.length (p 0) else tower ys.length (p 1)
  refine ⟨subst f t,(feed q f).trans ?_,(feed r f).trans ?_⟩
  · simpa only [f,ite_eq_left rfl,List.length_map] using strip B (xs.map (subst f)) (p 0)
  · simpa only [f,ite_eq_right (Ne.symm h),List.length_map] using strip B (ys.map (subst f)) (p 1)

theorem longer (B : Basis R) (h : xs.length < ys.length)
    (q : Path R t (spine (p j) xs)) (r : Path R t (spine (p j) ys)) : Fork R := by
  let d := ys.length - xs.length - 1
  let eat := tower (d+1) (p 1)
  let junk := List.replicate d i
  let fill := eat :: junk
  let f (_ : Nat) := tower ys.length i
  let pad := fill ++ [p 0]
  have eq : (xs.map (subst f) ++ fill).length = ys.length := by
    simp only [List.length_append,List.length_map,fill,List.length_cons,junk,List.length_replicate]
    unfold d
    omega
  have less := strip B (xs.map (subst f) ++ fill) i
  rw [eq, append] at less
  have more := strip B (ys.map (subst f)) i
  rw [List.length_map] at more
  refine ⟨spine (subst f t) pad, (tailPath (feed q f) pad).trans ?_,
    (tailPath (feed r f) pad).trans ((tailPath more pad).trans ?_)⟩
  · rw [show pad = fill ++ [p 0] from rfl,append]
    exact (pair less .refl).trans (B.I _)
  · have finish := strip B (junk ++ [p 0]) (p 1)
    rw [show (junk ++ [p 0]).length = d+1 by simp [junk]] at finish
    exact (tailPath (B.I eat) (junk ++ [p 0])).trans finish

def Clash (R : System 4) :=
  ∃ t j l xs ys, Path R t (spine (p j) xs) ∧ Path R t (spine (p l) ys) ∧
    (j ≠ l ∨ xs.length ≠ ys.length)

theorem clashFork (B : Basis R) : Clash R → Fork R := by
  rintro ⟨t,j,l,xs,ys,q,r,h⟩
  by_cases eq : j = l
  · subst l
    have neq := h.resolve_left (fun ne => ne rfl)
    rcases Nat.lt_or_gt_of_ne neq with sm|lg
    · exact longer B sm q r
    · exact longer B lg r q
  · exact diff B eq q r

def absAt (n : Nat) : U → U
  | .sym a => k ◇ .sym a
  | .param m => if m = n then i else k ◇ p m
  | .app a b => s ◇ absAt n a ◇ absAt n b

def replace (n : Nat) (x : U) (j : Nat) : U := if j = n then x else p j

theorem beta (B : Basis R) (n : Nat) (a x : U) :
    Path R (absAt n a ◇ x) (subst (replace n x) a) := by
  induction a with
  | sym => exact B.K _ _
  | param j =>
    by_cases e : j = n
    · simp only [absAt,subst,replace,ite_eq_left e]; exact B.I _
    · simp only [absAt,subst,replace,ite_eq_right e]; exact B.K _ _
  | app _ _ l r => exact (B.S _ _ _).trans (pair l r)

theorem substIdOnClosed (f : Nat → U) (t : U) (h : t.Closed) : subst f t = t := by
  induction t with
  | sym => rfl
  | param => cases h
  | app _ _ l r => rw [subst,l h.1,r h.2]

theorem returnBody (B : Basis R) (n : Nat) (t : U) :
    Path R (absAt n t ◇ p n) t := by
  have e : subst (replace n (p n)) t = t := by
    induction t with
    | sym => rfl
    | param j =>
      by_cases h : j = n
      · subst j; exact ite_eq_left rfl
      · exact ite_eq_right h
    | app _ _ l r => rw [subst,l,r]
  have r := beta B n t (p n)
  rwa [e] at r

def Selects (R : System 4) (d : U) :=
  ∀ a b : U, Path R (d ◇ a ◇ b) a ∧ Path R (d ◇ a ◇ b) b

theorem closePair (B : Basis R) (h : Fork R) : ∃ d : U, d.Closed ∧ Selects R d := by
  obtain ⟨w,first,second⟩ := h
  let f (j : Nat) := if j = 0 then p 0 else p 1
  let d0 (t : U) := absAt 0 (absAt 1 (subst f t))
  have closed (t : U) : (d0 t).Closed := by
    unfold d0
    induction t with
    | param j =>
      by_cases h : j = 0
      · subst j; exact ⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩
      · simp only [subst,f,ite_eq_right h]
        exact ⟨trivial,trivial⟩
    | sym => exact ⟨⟨trivial,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩
    | app _ _ l r => exact ⟨⟨trivial,⟨⟨trivial,⟨trivial,trivial⟩⟩,l⟩⟩,r⟩
  have make : Path R (d0 w ◇ p 0 ◇ p 1) (subst f w) :=
    (pair (returnBody B 0 _) .refl).trans (returnBody B 1 _)
  have left : Path R (d0 w ◇ p 0 ◇ p 1) (p 0) := make.trans (specialize first f)
  have right : Path R (d0 w ◇ p 0 ◇ p 1) (p 1) := make.trans (specialize second f)
  refine ⟨d0 w,closed w,fun a b => ?_⟩
  let g (n : Nat) := if n = 0 then a else b
  have l := specialize left g
  have r := specialize right g
  simp only [subst,substIdOnClosed g _ (closed w)] at l r
  exact ⟨l,r⟩

def menu (d : U) : U :=
  d ◇ k ◇ (d ◇ s ◇ (d ◇ i ◇ (d ◇ .sym 3 ◇ (p 0 ◇ p 0 ◇ (p 0 ◇ p 0)))))

theorem direct (B : Basis R) (h : Fork R) : Bare R := by
  obtain ⟨d,c,q⟩ := closePair B h
  let f := absAt 0 (menu d)
  have bin (x y : U) (cx : x.Closed) (cy : y.Closed) : (absAt 0 (x ◇ y)).Closed := by
    have aux (a : U) (ha : a.Closed) : (absAt 0 a).Closed := by
      induction a with
      | sym => exact ⟨trivial,trivial⟩
      | param => cases ha
      | app _ _ l r => exact ⟨⟨trivial,l ha.1⟩,r ha.2⟩
    exact ⟨⟨trivial,aux x cx⟩,aux y cy⟩
  have branch (x y : U) (cx : x.Closed) (cy : (absAt 0 y).Closed) :
      (absAt 0 (d ◇ x ◇ y)).Closed := ⟨⟨trivial,bin _ _ c cx⟩,cy⟩
  have cf : f.Closed := branch _ _ trivial (branch _ _ trivial (branch _ _ trivial
    (branch _ _ trivial ⟨⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,⟨⟨trivial,trivial⟩,trivial⟩⟩)))
  have start := beta B 0 (menu d) f
  simp only [menu,subst,substIdOnClosed _ _ c] at start
  have h0 := start.trans (q _ _).2
  have h1 := h0.trans (q _ _).2
  have h2 := h1.trans (q _ _).2
  apply (bare_iff R).mpr
  refine ⟨f ◇ f,⟨cf,cf⟩,?_,h2.trans (q _ _).2⟩
  intro z
  cases z using Fin.cases with
  | zero => exact start.trans (q _ _).1
  | succ z => cases z using Fin.cases with
    | zero => exact h0.trans (q _ _).1
    | succ z => cases z using Fin.cases with
      | zero => exact h1.trans (q _ _).1
      | succ z =>
        have e : z = 0 := Subsingleton.elim ..
        subst z
        exact h2.trans (q _ _).1

theorem iff_bare (B : Basis R) : Clash R ↔ Bare R := by
  refine ⟨fun h => direct B (clashFork B h),?_⟩
  rintro ⟨w,_,h⟩
  have use (t : U) (c : t.Closed) : Path R (w ◇ p 0 ◇ p 1) (t ◇ p 0 ◇ p 1) :=
    pair (pair (h t c) .refl) .refl
  exact ⟨_,0,1,[],[],(use k trivial).trans (B.K _ _),
    (use (k ◇ i) ⟨trivial,trivial⟩).trans ((pair (B.K _ _) .refl).trans (B.I _)),
    .inl (by decide)⟩

/-- A response whose head can also disappear completely. -/
def Avoids (j : Nat) : U → Prop
  | .param n => n ≠ j
  | .sym _ => True
  | .app a b => Avoids j a ∧ Avoids j b

def Loss (R : System 4) :=
  ∃ t u j xs, Path R t (spine (p j) xs) ∧ Path R t u ∧ Avoids j u

private theorem drops (B : Basis R) (q : Path R t (spine (p j) xs))
    (r : Path R t b) (h : Avoids j b) :
    ∃ w z : U, Path R w (p 0) ∧ Path R w z ∧ z.Closed := by
  let f (n : Nat) := if n = j then tower xs.length (p 0) else k
  refine ⟨subst f t,subst f b,(feed q f).trans ?_,specialize r f,?_⟩
  · simpa only [f,ite_eq_left rfl,List.length_map] using strip B (xs.map (subst f)) (p 0)
  · clear r
    induction b with
    | sym => trivial
    | param n => simp only [subst,f,ite_eq_right (show n ≠ j from h)]; trivial
    | app _ _ l r => exact ⟨l h.1,r h.2⟩

def Cert (R : System 4) := ∃ b r, Exit R b r

theorem iff_exit (B : Basis R) : Loss R ↔ Cert R := by
  constructor
  · rintro ⟨t,u,j,xs,q,r,h⟩
    obtain ⟨w,z,l,e,c⟩ := drops B q r h
    let f (_ : Nat) := p 0
    let b := absAt 0 (subst f w)
    have cb : b.Closed := by
      unfold b
      clear l e b
      induction w with
      | sym => exact ⟨trivial,trivial⟩
      | param => trivial
      | app _ _ a b => exact ⟨⟨trivial,a⟩,b⟩
    refine ⟨view b,view z,?_⟩
    have go : Path R (b ◇ p 0) (subst f w) := returnBody B _ _
    unfold Exit
    rw [put_view b cb,put_view z c]
    refine ⟨go.trans (specialize l f),go.trans ?_⟩
    have d := specialize e f
    rwa [substIdOnClosed f z c] at d
  · rintro ⟨b,r,l,h⟩
    refine ⟨_,_,0,[],l,h,?_⟩
    clear h
    induction r with
    | app _ _ a b => exact ⟨a,b⟩
    | _ => trivial

theorem necessary (B : Basis R) (h : ¬ Cert R)
    (q : Path R t (spine (p j) xs)) (r : Path R t u) : ¬ Avoids j u :=
  fun e => h ((iff_exit B).mp ⟨_,_,_,_,q,r,e⟩)

theorem bareExit (B : Basis R) (h : Bare R) : Cert R := by
  obtain ⟨g,_,all⟩ := h
  apply (iff_exit B).mp
  refine ⟨g ◇ p 0,k,0,[],(pair (all i trivial) .refl).trans (B.I _),
    (pair (all (k ◇ k) ⟨trivial,trivial⟩) .refl).trans (B.K _ _),trivial⟩

theorem switchTests (m : T) :
    (Clash (gate m) ↔ Bare (gate m)) ∧ (Clash (Unary.system m) ↔ Bare (Unary.system m)) ∧
    (Loss (gate m) ↔ Cert (gate m)) ∧ (Loss (Unary.system m) ↔ Cert (Unary.system m)) :=
  ⟨iff_bare (gateBasis m),iff_bare (unaryBasis m),iff_exit (gateBasis m),iff_exit (unaryBasis m)⟩

theorem controls :
    (Clash (gate T.I) ∧ Clash (Unary.system T.I)) ∧
    (Loss (gate Strict.switch) ∧ ¬ Clash (gate Strict.switch)) ∧
    (Loss (Unary.system Strict.switch) ∧ ¬ Clash (Unary.system Strict.switch)) ∧
    (¬ Loss (gate loop) ∧ ¬ Loss (Unary.system loop)) := by
  refine ⟨⟨(iff_bare (gateBasis _)).mpr Machine.yesInstance,
    (iff_bare (unaryBasis _)).mpr (Unary.generates .refl)⟩,
    ⟨(iff_exit (gateBasis _)).mpr ⟨_,_,Strict.gateExit⟩,
      fun h => Strict.gateStrict.2 ((iff_bare (gateBasis _)).mp h)⟩,
    ⟨(iff_exit (unaryBasis _)).mpr ⟨_,_,Strict.unaryExit⟩,
      fun h => Strict.unaryStrict.2 ((iff_bare (unaryBasis _)).mp h)⟩,?_,?_⟩
  · intro h
    obtain ⟨_,_,e⟩ := (iff_exit (gateBasis _)).mp h
    exact Machine.noInstance true (admits (ordinaryGate _) e true)
  · intro h
    obtain ⟨_,_,e⟩ := (iff_exit (unaryBasis _)).mp h
    exact Unary.excluded loop_closed loop_dark true (admits (ordinaryUnary _) e true)

end Presentation.Choice.Response
