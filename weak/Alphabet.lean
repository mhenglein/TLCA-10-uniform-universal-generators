import Delay
import PlugOnce

/-! The nullary problem is exactly the unary one with a possibly smaller
    alphabet of targets. Only the targets are restricted. -/
namespace Presentation.Choice.Alphabet
open WeakCL Four Splice Response Delay
abbrev P := Pattern 4
variable {m : T} {a b c t u v x : U} {j : Fin 4}

/-- Letters which can be whole boxes. -/
def Printed (m : T) (j : Fin 4) :=
  ∃ d ∈ alternatives m, Red d (Four.head j)

def Good (m : T) : U → Prop
  | .sym j => j = 3 ∨ ¬ Printed m j
  | .param _ => False
  | .app a b => Good m a ∧ Good m b

theorem gz (m : T) : Good m z := .inl rfl

def encode : U → U
  | .sym j => k ◇ .sym j ◇ z
  | .param _ => z
  | .app a b => encode a ◇ encode b

theorem tagged (t : U) : (encode t).Closed ∧ ¬ Pure (encode t) := by
  induction t with
  | sym => exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,fun h => by cases h.2⟩
  | param => exact ⟨trivial,fun h => by cases h⟩
  | app _ _ l r => exact ⟨⟨l.1,r.1⟩,fun h => l.2 h.1⟩

theorem leaf (g : Good m (.sym j)) (p : Rel m (.sym j) u) : u = .sym j := by
  cases p with
  | sym => rfl
  | box e r _ =>
    rcases g with eq|h
    · subst j; rfl
    · exact (h ⟨_,e,r⟩).elim

theorem decode (g : Good m t) (p : Rel m (encode t) u) : Path (Unary.system m) u t := by
  induction t generalizing u with
  | param => cases g
  | sym j =>
    change Rel m (k ◇ .sym j ◇ z) u at p
    cases p with
    | box _ _ c => exact ((tagged (.sym j)).2 c).elim
    | @app _ _ _ r l _ =>
      obtain ⟨_,_,q,f,h⟩ := split l r
      cases leaf g h
      exact q.trans ((pair (atom f _) .refl).trans ((unaryBasis m).K _ _))
  | app a b l r =>
    change Rel m (encode a ◇ encode b) u at p
    cases p with
    | box _ _ c => exact ((tagged (a ◇ b)).2 c).elim
    | app f h => exact pair (l g.1 f) (r g.2 h)

def images : U → List U
  | .sym j => [.sym j,z]
  | .param j => [.param j]
  | .app a b => z :: (images a).flatMap fun f => (images b).map fun d => f ◇ d

theorem finite (p : Rel m t u) : u ∈ images t := by
  induction p with
  | sym | param => exact .head _
  | app _ _ l r => exact .tail _ (List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩)
  | @box t _ _ _ c =>
    cases t with
    | sym => exact .tail _ (.head _)
    | param => cases c
    | app => exact .head _

def patterns : P → List P
  | .fixed t => (images t).map Pattern.fixed
  | .hole => [.hole]
  | .app l r => .fixed z :: (patterns l).flatMap fun p => (patterns r).map fun q => .app p q

private theorem noTag (p : P) (h : Pure (p.fill (encode t))) : holes p = 0 := by
  induction p with
  | fixed => rfl
  | hole => exact ((tagged t).2 h).elim
  | app _ _ l r => rw [holes,l h.1,r h.2]

theorem recover (g : Good m t) (p : P) (r : Rel m (p.fill (encode t)) u) :
    ∃ q ∈ patterns p, holes q = holes p ∧ Path (Unary.system m) u (q.fill t) := by
  induction p generalizing u with
  | fixed => exact ⟨_,List.mem_map.mpr ⟨_,finite r,rfl⟩,rfl,.refl⟩
  | hole => exact ⟨_,.head _,rfl,decode g r⟩
  | app a b l f =>
    rw [Pattern.fill] at r
    cases r with
    | box _ _ c => exact ⟨_,.head _,(noTag (.app a b) c).symm,.refl⟩
    | app h d =>
      obtain ⟨p,hp,e,rp⟩ := l h
      obtain ⟨q,hq,e',rq⟩ := f d
      exact ⟨.app p q,.tail _ (List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hq,rfl⟩⟩),
        by rw [holes,holes,e,e'],pair rp rq⟩

/-- A marker for throwing away either member of a pair, over the
    restricted alphabet even if K itself is not available. -/
theorem eraser (m : T) : ∃ e, Good m e ∧ ∀ a, Path (Unary.system m) (e ◇ a) z := by
  by_cases h : Printed m 0
  · obtain ⟨d,f,r⟩ := h
    have q : Path (Unary.system m) (z ◇ z) (k ◇ z) := openBox (t := k) f r (show Pure k from trivial) z
    exact ⟨z ◇ z,⟨gz _,gz _⟩,fun a => (pair q .refl).trans ((unaryBasis m).K _ _)⟩
  · exact ⟨k ◇ z,⟨.inr h,gz _⟩,fun a => (unaryBasis m).K _ _⟩

def nest (q : P) : P → P
  | .hole => q
  | .fixed t => .fixed t
  | .app a b => .app (nest q a) (nest q b)

theorem one (q p : P) (h : holes q = 1) : holes (nest q p) = holes p := by
  induction p with
  | hole => exact h
  | fixed => rfl
  | app _ _ l r => rw [nest,holes,l,r,holes]

theorem fill (q p : P) (t : U) : (nest q p).fill t = p.fill (q.fill t) := by
  induction p with
  | fixed | hole => rfl
  | app _ _ l r => rw [nest,Pattern.fill,l,r,Pattern.fill]

def Restricted (m : T) (x : U) :=
  ∃ p : P, holes p = 1 ∧ ∀ t, Good m t → Path (Unary.system m) x (p.fill t)

/-- A finite cover by patterns already gives a single fixed pattern.
    The second request can be discarded if the first pattern works,
    and the first request can be discarded if it fails. -/
theorem uniformize (ps : List P)
    (cover : ∀ t, Good m t → ∃ p ∈ ps, holes p = 1 ∧ Path (Unary.system m) x (p.fill t)) :
    Restricted m x := by
  suffices ∀ n, ps.length = n → Restricted m x from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing ps with
  | ind n ih =>
    intro len
    subst n
    cases ps with
    | nil =>
      obtain ⟨_,a,_⟩ := cover _ (gz _)
      cases a
    | cons p ps =>
      obtain ⟨e,g,d⟩ := eraser m
      let l : P := .app (.app (.fixed e) .hole) (.fixed z)
      let r : P := .app (.fixed z) (.app (.fixed e) .hole)
      by_cases f : ∀ t, Good m t → holes p = 1 ∧ Path (Unary.system m) x (p.fill (l.fill t))
      · refine ⟨nest l p,(one l p rfl).trans (f _ (gz m)).1,fun t h => ?_⟩
        rw [fill]
        exact (f t h).2
      · obtain ⟨a,w⟩ := Classical.not_forall.mp f
        have ga : Good m a := Classical.byContradiction fun na => w fun ha => (na ha).elim
        refine ih (ps.map (nest r)).length (by simp) (ps.map (nest r)) ?_ rfl
        intro t h
        obtain ⟨q,hq,j,y⟩ := cover (e ◇ a ◇ (e ◇ t)) ⟨⟨g,ga⟩,g,h⟩
        rcases List.mem_cons.mp hq with eq|mem
        · subst q
          exact (w fun _ => ⟨j,y.trans (Once.lift p (pair .refl (d t)))⟩).elim
        · refine ⟨_,List.mem_map.mpr ⟨q,mem,rfl⟩,(one r q rfl).trans j,?_⟩
          rw [fill]
          exact y.trans (Once.lift q (pair (d a) .refl))

theorem forward (h : m.Closed true) {p : P} (u : 0 < holes p)
    (g : Once.Produces (gate m) x p) : Restricted m x := by
  obtain ⟨q,c,r⟩ := Once.sameSource (Once.byK (ordinaryGate _)) u g
  apply uniformize (patterns q)
  intro t ht
  obtain ⟨v,path,box⟩ := project h (r _ (tagged t).1) (same _ _)
  obtain ⟨s,f,n,step⟩ := recover ht q box
  exact ⟨s,f,n.trans c,path.trans step⟩

private theorem letter {j : Fin 4} (e : Printed m j) : Path (gate m) z (.sym j) := by
  obtain ⟨d,f,r⟩ := e
  have q := ordinaryGate m r
  change Path (gate m) (put d) (put (view (.sym j))) at q
  rw [put_view (.sym j) trivial] at q
  exact .cons (putStep (.pick f)) q

theorem expand (m : T) (c : t.Closed) :
    ∃ u, Good m u ∧ Path (gate m) u t := by
  induction t with
  | sym j =>
    by_cases h : Printed m j
    · exact ⟨_,gz _,letter h⟩
    · exact ⟨.sym j,.inr h,.refl⟩
  | param => cases c
  | app _ _ l r =>
    obtain ⟨u,g,p⟩ := l c.1
    obtain ⟨v,f,q⟩ := r c.2
    exact ⟨u ◇ v,⟨g,f⟩,pair p q⟩

theorem sameSource (h : m.Closed true) (x : U) :
    (∃ p, 0 < holes p ∧ Once.Produces (gate m) x p) ↔ Restricted m x := by
  constructor
  · rintro ⟨_,u,g⟩
    exact forward h u g
  · rintro ⟨p,u,g⟩
    refine ⟨p,by omega,fun t c => ?_⟩
    obtain ⟨v,d,q⟩ := expand m c
    exact (forget (g v d)).trans (Once.lift p q)

theorem classify (h : m.Closed true) (s : Bool) :
    Admits (gate m) s ↔ ∃ x, Restricted m x := by
  constructor
  · rintro ⟨x,p,u,_,g⟩
    exact ⟨x,forward h u g⟩
  · rintro ⟨x,r⟩
    obtain ⟨p,u,g⟩ := (sameSource h x).mpr r
    obtain ⟨q,c,f⟩ := Once.sameSource (Once.byK (ordinaryGate _)) u g
    exact ⟨x,q,by omega,fun _ => c,f⟩

theorem safe (h : m.Closed true) (a : ∀ j, ¬ Printed m j) (s : Bool) :
    Admits (gate m) s ↔ Admits (Unary.system m) s := by
  refine ⟨fun q => ?_,Unary.included⟩
  obtain ⟨x,p,c,g⟩ := (classify h s).mp q
  have good (t : U) (b : t.Closed) : Good m t := by
    induction t with
    | param => cases b
    | sym j => exact .inr (a j)
    | app _ _ l r => exact ⟨l b.1,r b.2⟩
  exact ⟨x,p,by omega,fun _ => c,fun t b => g t (good t b)⟩

private theorem ordinary {d r : T} (c : d.Closed true) (q : Red d r) : r.Closed true := by
  have t := Inert.ordinary (ds := []) q
  clear q
  induction t with
  | refl => exact c
  | cons s _ f => exact f (Inert.pureStep s c).2

theorem notZ (h : m.Closed true) : ¬ Printed m 3 := by
  rintro ⟨d,e,r⟩
  have c : d.Closed true := by
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact ⟨h,trivial⟩
    · exact ⟨h,trivial,rfl⟩
  cases ordinary c r

def probe : U := z ◇ k ◇ p 0 ◇ p 1 ◇ i

private theorem answers (h : m.Closed true) (e : Printed m j) :
    ∃ n xs, Path (gate m) probe (spine (p n) xs) ∧ j.val + n = xs.length + 1 := by
  have q : Path (gate m) probe (.sym j ◇ k ◇ p 0 ◇ p 1 ◇ i) :=
    pair (pair (pair (pair (letter e) .refl) .refl) .refl) .refl
  have b := gateBasis m
  cases j using Fin.cases with
  | zero =>
    exact ⟨1,[],q.trans ((pair (pair (b.K _ _) .refl) .refl).trans (b.K _ _)),
      rfl⟩
  | succ j => cases j using Fin.cases with
    | zero =>
      exact ⟨1,[i],q.trans ((pair (b.S _ _ _) .refl).trans (pair (b.K _ _) .refl)),
        rfl⟩
    | succ j => cases j using Fin.cases with
      | zero =>
        exact ⟨0,[i],q.trans ((pair (pair (pair (b.I _) .refl) .refl) .refl).trans
          (pair (b.K _ _) .refl)),rfl⟩
      | succ j =>
        have eq : j = 0 := Subsingleton.elim ..
        subst j
        exact (notZ h e).elim

theorem unique (h : m.Closed true) (no : ¬ Bare (gate m)) {l : Fin 4}
    (e : Printed m j) (f : Printed m l) : j = l := by
  obtain ⟨n,xs,q,a⟩ := answers h e
  obtain ⟨n',ys,r,b⟩ := answers h f
  have eq : ¬ (n ≠ n' ∨ xs.length ≠ ys.length) :=
    fun d => no ((iff_bare (gateBasis _)).mp ⟨_,_,_,_,_,q,r,d⟩)
  apply Fin.ext
  omega

/-- A separation of arities would have to lose just one raw letter. -/
theorem gap (h : m.Closed true) (s : Bool) (yes : Admits (gate m) s)
    (no : ¬ Admits (Unary.system m) s) :
    ¬ Cert (gate m) ∧ ∃ j, j ≠ 3 ∧ Printed m j ∧ ∀ l, Printed m l → j = l := by
  have avoid : ¬ Cert (gate m) := by
    intro c
    obtain ⟨_,_,r⟩ := (tests h).2.mp c
    exact no (admits (ordinaryUnary _) r s)
  refine ⟨avoid,?_⟩
  by_cases a : ∀ j, ¬ Printed m j
  · exact (no ((safe h a s).mp yes)).elim
  obtain ⟨j,d⟩ := Classical.not_forall.mp a
  have e := Classical.byContradiction d
  exact ⟨j,fun eq => notZ h (eq ▸ e),e,fun _ f =>
    unique h (fun b => avoid (bareExit (gateBasis m) b)) e f⟩

end Presentation.Choice.Alphabet
