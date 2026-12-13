import SavedStore

/-! One reset word suffices. Its letters serve both programs,
    including in the unary system, which needs an actual input. -/
namespace Presentation.Choice.Saved
open WeakCL T Four Machine Splice
open Register (B reset init run unfoldRun)
open Carrier (Walk cell stream reader next readCell nextCell)

variable {a e x y q u : T} {l : List T} {R : System 4}

/-- The first argument is supplied even before a unary commitment. -/
def start (x : T) (l : List T) := l.foldl T.app (Z ⬝ x) ⬝ init
def source (x : T) (l : List T) := run ⬝ start x l

def Ready (R : System 4) (y q : T) :=
  Path R (put y) (put B) ∧ Path R (put y) (put (D ⬝ B ⬝ q))

theorem inputPath {z : T} (m : z ∈ alternatives a) (p : Red z e)
    (c : e.Closed true) (x : T) (l : List T) :
    Path (Unary.system a) (put (l.foldl T.app (Z ⬝ x)))
      (put (l.foldl T.app (e ⬝ x))) := by
  have r : Path (Unary.system a) (put (Z ⬝ x)) (put (e ⬝ x)) := by
    apply Delay.openBox (t := put e) m
    · rwa [view_put c]
    · unfold Delay.Pure
      rwa [view_put c]
  suffices ∀ {t u : T}, Path (Unary.system a) (put t) (put u) →
      Path (Unary.system a) (put (l.foldl T.app t)) (put (l.foldl T.app u)) from
    this r
  induction l with
  | nil => exact fun h => h
  | cons v _ ih =>
    intro t u g
    exact ih (t := t ⬝ v) (u := u ⬝ v) (pair g .refl)

theorem beginWalk (c : a.Closed true) (p : Red e (program a))
    (r : Red (l.foldl T.app (a ⬝ x)) B) :
    Ready (Unary.system (selector a e)) (start x l) (stream 0) := by
  have pick := inputPath (.head _) (live a e) c x l
  have save := inputPath (.tail _ (.head _)) ((stored a e).trans p) (closed c) x l
  have o : Ordinary (Unary.system (selector a e)) := ordinaryUnary _
  obtain ⟨t,h⟩ := history a I (x :: l)
  have clearLive : Red (l.foldl T.app (a ⬝ x) ⬝ init) B := (r.left init).trans (reset _)
  have advanceState' (u : T) : Red (D ⬝ l.foldl T.app (a ⬝ x) ⬝ u ⬝ init)
      (D ⬝ B ⬝ (init ⬝ u)) :=
    (update _ u init).trans ((clearLive.right D).left _)
  have clear : Red (l.foldl T.app (program a ⬝ x) ⬝ init) (D ⬝ B ⬝ stream 0) :=
    (h.left init).trans ((advanceState' t).trans (.single (.right .k)))
  exact ⟨(pair pick .refl).trans (o clearLive),
    (pair save .refl).trans (o clear)⟩

theorem advanceState (q v : T) :
    Red (D ⬝ B ⬝ q ⬝ v) (D ⬝ B ⬝ (v ⬝ q)) :=
  (update B q v).trans (((reset v).right D).left _)

def At (R : System 4) (x : T) (l : List T) (q : T) :=
  ∃ y, Path R (put (source x l)) (put (run ⬝ y)) ∧ Ready R y q

theorem follow (o : Ordinary R) (w : Walk q u) : At R x l q → At R x l u := by
  induction w with
  | ski r =>
    rintro ⟨y,p,b,d⟩
    exact ⟨y,p,b,d.trans (o (r.right _))⟩
  | skip t q =>
    rintro ⟨y,p,b,d⟩
    have skip := (unfoldRun y).trans (.single .k)
    have adv := (advanceState (lam cell ⬝ t ⬝ q) (lam next)).trans ((nextCell t q).right _)
    exact ⟨y ⬝ lam next,p.trans (o skip),
      (pair b .refl).trans (o (reset _)), (pair d .refl).trans (o adv)⟩
  | trans _ _ f g => exact fun r => g (f r)

theorem output (o : Ordinary R) (h : Ready R (start x l) (stream 0))
    (t : Term 4) (c : t.Closed) :
    Path R (put (source x l)) (put (K ⬝ (run ⬝ B)) ◇ (put (D ⬝ B) ◇ t)) := by
  obtain ⟨u,w⟩ := Carrier.cover t c
  obtain ⟨y,p,b,d⟩ := follow o w (x := x) (l := l) ⟨_,.refl,h⟩
  have read := (advanceState (lam cell ⬝ view t ⬝ u) (lam reader)).trans
    ((readCell (view t) u).right _)
  have showEntry := (pair d .refl).trans (o read)
  rw [put,put_view t c] at showEntry
  exact p.trans ((o (unfoldRun y)).trans
    (pair (pair .refl (pair .refl ((pair b .refl).trans (o (reset _))))) showEntry))

theorem generates (c : a.Closed true) (p : Red e (program a))
    (r : Red (l.foldl T.app (a ⬝ x)) B) (one : Bool) :
    Admits (Unary.system (selector a e)) one :=
  ⟨put (source x l),.app (.fixed (put (K ⬝ (run ⬝ B)))) (.app (.fixed (put (D ⬝ B))) .hole),
   Nat.zero_lt_one,fun _ => rfl,output (ordinaryUnary _) (beginWalk c p r)⟩

theorem separation (c : a.Closed true) (r : Red (l.foldl T.app (a ⬝ x)) B) (one : Bool) :
    (Admits (gate (selector a (program a))) one ∧
      ¬ Carrier.Passes (gate (selector a (program a)))) ∧
    (Admits (Unary.system (selector a (program a))) one ∧
      ¬ Carrier.Passes (Unary.system (selector a (program a)))) := by
  have yes := generates c .refl r one
  have no := outside c (closed c) .refl
  exact ⟨⟨Unary.included yes,no.1⟩,yes,no.2⟩

theorem letters (m : a ∈ [I,K,S]) :
    a.Closed true ∧ Red ([I,I].foldl T.app (a ⬝ B)) B := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨rfl,.cons (.left (.left (.i rfl))) (((reset I).left I).trans (reset I))⟩
  · exact ⟨trivial,.cons (.left .k) (reset I)⟩
  · exact ⟨trivial,.cons .s (((reset I).left _).trans (reset _))⟩

theorem bare (m : a ∈ [I,K,S]) :
    Path (Unary.system (selector a (program a))) (put (source B [I,I]))
      (put (K ⬝ (run ⬝ B) ⬝ (D ⬝ B ⬝ Z))) :=
  output (ordinaryUnary _) (beginWalk (letters m).1 .refl (letters m).2) (put Z) (put_closed Z)

end Presentation.Choice.Saved
