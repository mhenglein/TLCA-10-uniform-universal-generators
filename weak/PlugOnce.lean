import Splice
import RowResult

/-! The K context permits a choice of a single output position. It
    also permits simultaneous, independently chosen closed fillings. -/
namespace Presentation.Choice.Once
open WeakCL Four
variable {n : Nat} {R : System n} {x v : Term n} {p W : Pattern n}

def Produces (R : System n) (x : Term n) (p : Pattern n) :=
  ∀ t, t.Closed → Path R x (p.fill t)

structure Erases (R : System n) (W : Pattern n) (v : Term n) : Prop where
  one : holes W = 1
  closed : ∀ t, t.Closed → (W.fill t).Closed
  drop : ∀ t, t.Closed → Path R (W.fill t) v

theorem lift {t u : Term n} (p : Pattern n) (g : Path R t u) :
    Path R (p.fill t) (p.fill u) := by
  induction p with
  | fixed => exact .refl
  | hole => exact g
  | app _ _ l r => exact pair l r

/-- Choose the same occurrence before seeing any input. -/
theorem retain (e : Erases R W v) (h : p.uses) :
    ∃ q : Pattern n, holes q = 1 ∧ ∀ t, t.Closed → Path R (p.fill (W.fill t)) (q.fill t) := by
  induction p with
  | fixed => cases h
  | hole => exact ⟨W,e.one,fun _ _ => .refl⟩
  | app p q l r =>
    rcases h with h|h
    · obtain ⟨w,c,f⟩ := l h
      exact ⟨.app w (.fixed (q.fill v)),by rw [holes,c,holes],
        fun t d => pair (f t d) (lift q (e.drop t d))⟩
    · obtain ⟨w,c,f⟩ := r h
      exact ⟨.app (.fixed (p.fill v)) w,by rw [holes,holes,c],
        fun t d => pair (lift p (e.drop t d)) (f t d)⟩

theorem sameSource (e : Erases R W v) (h : 0 < holes p) (g : Produces R x p) :
    ∃ q : Pattern n, holes q = 1 ∧ Produces R x q := by
  obtain ⟨w,c,f⟩ := retain e ((uses p).mpr h)
  exact ⟨w,c,fun t d => (g _ (e.closed t d)).trans (f t d)⟩

theorem equivalent (e : Erases R W v) : Uniform R ↔ Single R := by
  refine ⟨?_,single_uniform⟩
  rintro ⟨x,p,u,_,g⟩
  obtain ⟨q,c,f⟩ := sameSource e u g
  exact ⟨x,q,by rw [c]; decide,fun _ => c,f⟩

/-- One occurrence in q contains the whole ordered tuple of fillings. -/
def bundle : (k : Nat) → (Fin (k+1) → Term n) → Term n
  | 0, ts => ts 0
  | k+1, ts => ts 0 ◇ bundle k (fun j => ts j.succ)

theorem bundled (k : Nat) (ts : Fin (k+1) → Term n) (c : ∀ i, (ts i).Closed) :
    (bundle k ts).Closed := by
  induction k with
  | zero => exact c 0
  | succ k ih => exact ⟨c 0,ih _ (fun j => c j.succ)⟩

theorem independent (e : Erases R W v) (h : 0 < holes p) (g : Produces R x p) :
    ∃ q : Pattern n, holes q = 1 ∧ ∀ k (ts : Fin (k+1) → Term n),
      (∀ i, (ts i).Closed) → Path R x (q.fill (bundle k ts)) := by
  obtain ⟨q,c,f⟩ := sameSource e h g
  exact ⟨q,c,fun k ts d => f _ (bundled k ts d)⟩

def copies : Nat → Pattern n
  | 0 => .hole
  | k+1 => .app .hole (copies k)

def replace (a : Pattern n) : Pattern n → Pattern n
  | .hole => a
  | .fixed y => .fixed y
  | .app l r => .app (replace a l) (replace a r)

theorem count (k : Nat) (p : Pattern n) : holes (replace (copies k) p) = (k+1) * holes p := by
  induction p with
  | hole =>
    simp only [replace,holes,Nat.mul_one]
    induction k with
    | zero => rfl
    | succ k ih => simp only [copies,holes,ih]; omega
  | fixed => simp [replace,holes]
  | app _ _ l r => simp only [replace,holes,l,r,Nat.mul_add]

theorem fill (k : Nat) (p : Pattern n) (t : Term n) :
    (replace (copies k) p).fill t = p.fill (bundle k (fun _ => t)) := by
  induction p with
  | fixed => rfl
  | app _ _ l r => simp only [replace,Pattern.fill,l,r]
  | hole =>
    simp only [replace,Pattern.fill]
    induction k with
    | zero => rfl
    | succ k ih => simp only [copies,Pattern.fill,bundle,ih]

theorem exactCount (e : Erases R W v) (k : Nat) : Signal.Exactly R (k+1) ↔ Single R := by
  constructor
  · rintro ⟨x,p,h,g⟩
    exact (equivalent e).mp ⟨x,p,by omega,by simp,g⟩
  · rintro ⟨x,p,u,_,g⟩
    obtain ⟨q,c,f⟩ := independent e u g
    refine ⟨x,replace (copies k) q,by rw [count,c,Nat.mul_one],?_⟩
    intro t d
    rw [fill]
    exact f k _ (fun _ => d)

def eraseK : Pattern 4 := .app (.fixed (put (T.K ⬝ T.K))) .hole

theorem byK {A : System 4} (o : Splice.Ordinary A) : Erases A eraseK (put T.K) := by
  refine ⟨rfl,fun _ c => ⟨put_closed _,c⟩,?_⟩
  intro t c
  have d := o (show Red (T.K ⬝ T.K ⬝ view t) T.K from .single .k)
  change Path A (put (T.K ⬝ T.K) ◇ put (view t)) (put T.K) at d
  rw [put_view t c] at d
  exact d

theorem gateCounts (m : T) (k : Nat) : (Uniform (gate m) ↔ Single (gate m)) ∧
    (Signal.Exactly (gate m) (k+1) ↔ Single (gate m)) :=
  ⟨equivalent (byK (Splice.ordinaryGate m)),exactCount (byK (Splice.ordinaryGate m)) k⟩

theorem unaryCounts (m : T) (k : Nat) :
    (Uniform (Unary.system m) ↔ Single (Unary.system m)) ∧
    (Signal.Exactly (Unary.system m) (k+1) ↔ Single (Unary.system m)) :=
  ⟨equivalent (byK (Splice.ordinaryUnary m)),exactCount (byK (Splice.ordinaryUnary m)) k⟩

end Presentation.Choice.Once
