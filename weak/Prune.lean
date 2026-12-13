import Opaque

/-! Disjoint moves for ordinary SKI plus guarded deletion. Following
    Peng's development square, with a fourth contractum retaining its
    entire left child. The budget pays only for discarded data there. -/
namespace Shield
open WeakCL T

inductive Wave (P : T → Prop) : T → T → Prop
  | refl {t} : Wave P t t
  | app {x y a b} : Wave P x y → Wave P a b → Wave P (x ⬝ a) (y ⬝ b)
  | k {a b} : P a → P b → Wave P (K ⬝ a ⬝ b) a
  | s {a b c} : P a → P b → P c → Wave P (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : P a → Wave P (I ⬝ a) a
  | drop {x a} : Cut x a → P a → Wave P (x ⬝ a) x

abbrev Free := Wave (fun _ => True)
abbrev Reach := Star Free
def Hered (P : T → Prop) := ∀ ⦃x y⦄, P x → Reach x y → P y
def Back (P : T → Prop) := ∀ ⦃x y⦄, Reach x y → P y → P x

variable {P Q : T → Prop} {a b c x y u v z : T} {k : Nat}

theorem ordinary (r : Red x y) : Reach x y := by
  apply r.map id
  intro _ _ e
  change Free _ _
  induction e with
  | k => exact .k trivial trivial
  | s => exact .s trivial trivial trivial
  | i => exact .i trivial
  | left _ ih => exact .app ih .refl
  | right _ ih => exact .app .refl ih

theorem pair (p : Reach x y) (q : Reach a b) : Reach (x ⬝ a) (y ⬝ b) :=
  (p.map (· ⬝ a) (fun e => .app e .refl)).trans
    (q.map (y ⬝ ·) (fun e => .app .refl e))

namespace Wave

theorem mono (d : Wave P x y) (l : ∀ t, P t → Q t) : Wave Q x y := by
  induction d with
  | refl => exact .refl
  | app _ _ f a => exact .app f a
  | k p q => exact .k (l _ p) (l _ q)
  | s p q r => exact .s (l _ p) (l _ q) (l _ r)
  | i p => exact .i (l _ p)
  | drop h p => exact .drop h (l _ p)

theorem red (d : Wave P x y) : Reach x y := .single (d.mono fun _ _ => trivial)

theorem factor (d : Wave P x y) : ∃ z, Blur x z ∧ Red z y := by
  induction d with
  | refl => exact ⟨_,.same _,.refl⟩
  | k => exact ⟨_,.same _,.single .k⟩
  | s => exact ⟨_,.same _,.single .s⟩
  | i => exact ⟨_,.same _,.single (.i rfl)⟩
  | drop h => exact ⟨_,h.blur,.refl⟩
  | app _ _ f g =>
    obtain ⟨_,e,p⟩ := f
    obtain ⟨_,d,r⟩ := g
    exact ⟨_,.app e d,p.app r⟩

theorem tail (d : Wave P x y) (l : k ≤ 2) : Tail k x ↔ Tail k y := by
  obtain ⟨_,f,r⟩ := d.factor
  exact ⟨fun h => (f.tail h l).red r,fun h => f.flip.tail (h.pre r) l⟩

theorem cut (d : Wave P x y) (e : Wave Q a b) : Cut x a ↔ Cut y b :=
  and_congr (d.tail (k := 2) (by decide)) (e.tail (k := 0) (by decide))

private theorem atK (h : Hered P) (p : P a) (q : P b) (d : Wave Q (K ⬝ a ⬝ b) y) :
    ∃ z, Wave Q a z ∧ Wave P y z := by
  cases d with
  | refl => exact ⟨_,.refl,.k p q⟩
  | k => exact ⟨_,.refl,.refl⟩
  | drop t => exact False.elim (notK1 t.1.dark)
  | app f e =>
    cases f with
    | drop t => exact False.elim (notK t.1.dark)
    | refl => exact ⟨_,.refl,.k p (h q e.red)⟩
    | app r s => cases r; exact ⟨_,s,.k (h p s.red) (h q e.red)⟩

private theorem atS (h : Hered P) (p : P a) (q : P b) (r : P c)
    (d : Wave Q (S ⬝ a ⬝ b ⬝ c) y) :
    ∃ z, Wave Q (a ⬝ c ⬝ (b ⬝ c)) z ∧ Wave P y z := by
  cases d with
  | refl => exact ⟨_,.refl,.s p q r⟩
  | s => exact ⟨_,.refl,.refl⟩
  | drop t => exact False.elim (notS2 t.1.dark)
  | app f e =>
    cases f with
    | drop t => exact False.elim (notS1 t.1.dark)
    | refl => exact ⟨_,.app (.app .refl e) (.app .refl e),.s p q (h r e.red)⟩
    | app g s =>
      cases g with
      | drop t => exact False.elim (notS t.1.dark)
      | refl => exact ⟨_,.app (.app .refl e) (.app s e),.s p (h q s.red) (h r e.red)⟩
      | app w a' =>
        cases w
        exact ⟨_,.app (.app a' e) (.app s e),.s (h p a'.red) (h q s.red) (h r e.red)⟩

private theorem atI (h : Hered P) (p : P a) (d : Wave Q (I ⬝ a) y) :
    ∃ z, Wave Q a z ∧ Wave P y z := by
  cases d with
  | refl => exact ⟨_,.refl,.i p⟩
  | i => exact ⟨_,.refl,.refl⟩
  | drop t => exact False.elim (notI t.1.dark)
  | app f e => cases f; exact ⟨_,e,.i (h p e.red)⟩

private theorem atCut (h : Hered P) (t : Cut x a) (p : P a) (d : Wave Q (x ⬝ a) y) :
    ∃ z, Wave Q x z ∧ Wave P y z := by
  cases d with
  | refl => exact ⟨_,.refl,.drop t p⟩
  | drop => exact ⟨_,.refl,.refl⟩
  | k => exact False.elim (notK1 t.1.dark)
  | s => exact False.elim (notS2 t.1.dark)
  | i => exact False.elim (notI t.1.dark)
  | app f e => exact ⟨_,f,.drop ((f.cut e).mp t) (h p e.red)⟩

theorem diamond (hp : Hered P) (hq : Hered Q) (d : Wave P x y) (e : Wave Q x z) :
    ∃ w, Wave Q y w ∧ Wave P z w := by
  induction d generalizing z with
  | refl => exact ⟨_,e,.refl⟩
  | k p q => exact atK hp p q e
  | s p q r => exact atS hp p q r e
  | i p => exact atI hp p e
  | drop t p => exact atCut hp t p e
  | app f a ih jh =>
    cases e with
    | refl => exact ⟨_,.refl,.app f a⟩
    | app g b =>
      obtain ⟨_,r,s⟩ := ih g
      obtain ⟨_,u,v⟩ := jh b
      exact ⟨_,.app r u,.app s v⟩
    | k p q =>
      obtain ⟨_,r,s⟩ := atK hq p q (.app f a)
      exact ⟨_,s,r⟩
    | s p q r =>
      obtain ⟨_,d,e⟩ := atS hq p q r (.app f a)
      exact ⟨_,e,d⟩
    | i p =>
      obtain ⟨_,r,s⟩ := atI hq p (.app f a)
      exact ⟨_,s,r⟩
    | drop t p =>
      obtain ⟨_,r,s⟩ := atCut hq t p (.app f a)
      exact ⟨_,s,r⟩

theorem strip (hp : Hered P) (d : Wave P x y) (p : Reach x z) :
    ∃ w, Reach y w ∧ Wave P z w := by
  induction p generalizing y with
  | refl => exact ⟨_,.refl,d⟩
  | cons e _ ih =>
    obtain ⟨_,a,b⟩ := diamond hp (fun _ _ _ _ => trivial) d e
    obtain ⟨_,f,g⟩ := ih b
    exact ⟨_,.cons a f,g⟩

end Wave

theorem join (p : Reach x y) (q : Reach x z) : ∃ w, Reach y w ∧ Reach z w := by
  induction p generalizing z with
  | refl => exact ⟨_,q,.refl⟩
  | cons e _ ih =>
    obtain ⟨_,a,b⟩ := e.strip (fun _ _ _ _ => trivial) q
    obtain ⟨_,f,g⟩ := ih a
    exact ⟨_,f,.cons b g⟩


open RankProof (pool covered pool_mono)

def Small (b : Nat) (x : T) := ∃ u ∈ pool b, Reach u x
abbrev Move (b : Nat) := Wave (Small b)
abbrev Route (b : Nat) := Star (Move b)

theorem hereditary (b) : Hered (Small b) := by
  rintro _ _ ⟨u,m,p⟩ r
  exact ⟨u,m,p.trans r⟩

theorem increase {b d : Nat} (l : b ≤ d) : ∀ t, Small b t → Small d t := by
  rintro _ ⟨u,m,p⟩
  exact ⟨u,pool_mono l m,p⟩

theorem raiseRoute {b d : Nat} (p : Route b x y) (l : b ≤ d) : Route d x y :=
  p.map id (fun m => m.mono (increase l))

theorem waveBudget (p : Free x y) : ∃ b, Move b x y := by
  have sm (z : T) : ∃ b, Small b z := by
    obtain ⟨b,m⟩ := covered z
    exact ⟨b,z,m,.refl⟩
  induction p with
  | refl => exact ⟨0,.refl⟩
  | @k a b =>
    obtain ⟨i,u⟩ := sm a
    obtain ⟨j,v⟩ := sm b
    exact ⟨max i j,.k (increase (by omega) _ u) (increase (by omega) _ v)⟩
  | @s a b c =>
    obtain ⟨i,u⟩ := sm a
    obtain ⟨j,v⟩ := sm b
    obtain ⟨k,w⟩ := sm c
    exact ⟨max i (max j k),.s (increase (by omega) _ u) (increase (by omega) _ v)
      (increase (by omega) _ w)⟩
  | @i a => obtain ⟨i,u⟩ := sm a; exact ⟨i,.i u⟩
  | @drop x a t => obtain ⟨i,u⟩ := sm a; exact ⟨i,.drop t u⟩
  | app _ _ ih jh =>
    obtain ⟨i,u⟩ := ih
    obtain ⟨j,v⟩ := jh
    exact ⟨max i j,.app (u.mono (increase (by omega))) (v.mono (increase (by omega)))⟩

theorem budget (p : Reach x y) : ∃ b, Route b x y := by
  induction p with
  | refl => exact ⟨0,.refl⟩
  | cons e _ ih =>
    obtain ⟨i,u⟩ := waveBudget e
    obtain ⟨j,v⟩ := ih
    exact ⟨max i j,.cons (u.mono (increase (by omega))) (raiseRoute v (by omega))⟩

structure Rank where
  test : Nat → T → Prop
  finite : ∀ t, Bdd (fun i => test i t)
  pull : ∀ i, Back (test i)
  stable : ∀ b, ∃ L, ∀ i, L ≤ i → ∀ ⦃t u⦄, Move b t u → test i t → test i u

structure Safe (f : Rank) (b L : Nat) : Prop where
  keep : ∀ i, L ≤ i → ∀ ⦃t u⦄, Move b t u → f.test i t → f.test i u
  low : ∀ i, L ≤ i → ∀ ⦃t⦄, Small b t → ¬ f.test i t

theorem safe (f : Rank) (b : Nat) : ∃ L, Safe f b L := by
  obtain ⟨m,h⟩ := f.stable b
  obtain ⟨n,g⟩ := Bdd.list (l := pool b) (p := fun t i => f.test i t) fun t _ => f.finite t
  refine ⟨max m n, fun i le => h i (by omega), ?_⟩
  rintro i le t ⟨u,m,r⟩ p
  have := g i ⟨u,m,f.pull i r p⟩
  omega

end Shield
