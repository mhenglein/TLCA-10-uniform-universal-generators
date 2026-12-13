import Splice

/-! A stopping choice can give a generator in a one-hole context even
    when no term can reach two specified atoms directly. -/
namespace Presentation.Choice.Splice.Strict
open WeakCL T Four Shield

variable {x y a b z m : T}

/-- This closed branch never returns anything after its first argument. -/
def Hidden (x : T) := Dark x ∨ ∃ d, Red x (K ⬝ d) ∧ Dark d

private theorem keep {u : T} (r : Red (K ⬝ u) y) :
    ∃ d, y = K ⬝ d ∧ Red u d := by
  generalize eq : K ⬝ u = v at r
  induction r generalizing u with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | cons s _ ih =>
    subst_vars
    cases s with
    | left e => cases e
    | right e =>
      obtain ⟨d,h,p⟩ := ih rfl
      exact ⟨_,h,.cons e p⟩

private theorem Hidden.red (h : Hidden x) (p : Red x y) : Hidden y := by
  rcases h with d | ⟨_,q,d⟩
  · exact .inl (d.red p)
  obtain ⟨_,g,r⟩ := p.join q
  obtain ⟨_,rfl,t⟩ := keep r
  exact .inr ⟨_,g,d.red t⟩

private theorem Hidden.after (h : Hidden x) (a : T) : Dark (x ⬝ a) := by
  rcases h with d|⟨_,p,d⟩
  · exact d.app a
  exact d.pre ((p.left a).trans (.single .k))

private theorem Hidden.neS2 (h : Hidden (S ⬝ x ⬝ a)) : False := by
  rcases h with d|⟨w,p,_⟩
  · exact notS2 d
  generalize e : S ⬝ x ⬝ a = t at p
  generalize f : K ⬝ w = u at p
  induction p generalizing x a with
  | refl => subst_vars; cases f
  | cons s _ ih =>
    cases e
    cases s with
    | right => exact ih rfl f
    | left s =>
      cases s with
      | left s => cases s
      | right => exact ih rfl f

private theorem Hidden.neK (h : Hidden K) : False := notK1 (h.after K)
private theorem Hidden.neS (h : Hidden S) : False := notS1 (h.after K)
private theorem Hidden.neI (h : Hidden I) : False := notK ((h.after K).red (.single (.i rfl)))

/-- Retain ordinary structure, substitute the first choice for Z,
    and give each hidden block an arbitrary image. -/
inductive Image (m : T) : T → T → Prop
  | k : Image m K K
  | s : Image m S S
  | i : Image m I I
  | letter : Image m Z (m ⬝ K)
  | free (n : Nat) : Image m (.var (n+1)) (.var (n+1))
  | app {x y a b : T} : Image m x y → Image m a b → Image m (x ⬝ a) (y ⬝ b)
  | hide {x y : T} : x.Closed true → Hidden x → Image m x y

private theorem total (m x : T) : ∃ y, Image m x y := by
  induction x with
  | K => exact ⟨_,.k⟩
  | S => exact ⟨_,.s⟩
  | I => exact ⟨_,.i⟩
  | var j =>
    cases j with
    | zero => exact ⟨_,.letter⟩
    | succ j => exact ⟨_,.free _⟩
  | app _ _ l r =>
    obtain ⟨_,p⟩ := l
    obtain ⟨_,q⟩ := r
    exact ⟨_,.app p q⟩

private theorem same (c : x.Closed true) : Image m x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => cases c
  | app _ _ l r => exact .app (l c.1) (r c.2)

private theorem inside (c : x.Closed true) (h : Hidden x)
    (e : Inert.Step (alternatives m) x y) (z : T) : ∃ w, Red z w ∧ Image m y w := by
  obtain ⟨s,d⟩ := Inert.pureStep e c
  exact ⟨_,.refl,.hide d (h.red (.single s))⟩

private theorem advance (c : m.Closed true) (h : Hidden (m ⬝ (K ⬝ I)))
    (e : Inert.Step (alternatives m) x y) (p : Image m x z) :
    ∃ w, Red z w ∧ Image m y w := by
  induction e generalizing z with
  | k =>
    cases p with
    | hide u d => exact inside u d .k _
    | app l _ =>
      cases l with
      | hide u d => exact ⟨_,.refl,.hide u.2 (.inl ((d.after I).red (.single .k)))⟩
      | app f v =>
        cases f with
        | hide _ d => exact d.neK.elim
        | k => exact ⟨_,.single .k,v⟩
  | s =>
    cases p with
    | hide u d => exact inside u d .s _
    | app l w =>
      cases l with
      | hide _ d => exact d.neS2.elim
      | app f v =>
        cases f with
        | hide _ d => exact (notS2 (d.after K)).elim
        | app g u =>
          cases g with
          | hide _ d => exact d.neS.elim
          | s => exact ⟨_,.single .s,.app (.app u w) (.app v w)⟩
  | i =>
    cases p with
    | hide u d => exact inside u d .i _
    | app f v =>
      cases f with
      | hide _ d => exact d.neI.elim
      | i => exact ⟨_,.single (.i rfl),v⟩
  | pick mem =>
    cases p with
    | hide u _ => cases u
    | letter =>
      simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ⟨_,.refl,same ⟨c,trivial⟩⟩
      · exact ⟨_,.refl,.hide ⟨c,trivial,rfl⟩ h⟩
  | left e ih =>
    cases p with
    | hide u d => exact inside u d (.left e) _
    | app f a =>
      obtain ⟨_,s,g⟩ := ih f
      exact ⟨_,s.left _,.app g a⟩
  | right e ih =>
    cases p with
    | hide u d => exact inside u d (.right e) _
    | app f a =>
      obtain ⟨_,s,g⟩ := ih a
      exact ⟨_,s.right _,.app f g⟩

private theorem project (c : m.Closed true) (h : Hidden (m ⬝ (K ⬝ I)))
    (p : Inert.Path (alternatives m) x y) (g : Image m x z) :
    ∃ w, Red z w ∧ Image m y w := by
  induction p generalizing z with
  | refl => exact ⟨_,.refl,g⟩
  | cons e _ ih =>
    obtain ⟨_,s,l⟩ := advance c h e g
    obtain ⟨_,r,t⟩ := ih l
    exact ⟨_,s.trans r,t⟩

theorem noPeak (c : m.Closed true) (h : Hidden (m ⬝ (K ⬝ I))) (t : Term 4)
    (p : Path (gate m) t (put K)) (q : Path (gate m) t (put S)) : False := by
  have ok : ∀ d ∈ alternatives m, d.Closed true := by
    intro d g
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl
    · exact ⟨c,trivial⟩
    · exact ⟨c,trivial,rfl⟩
  obtain ⟨z,g⟩ := total m (view t)
  obtain ⟨_,f,r⟩ := project c h (viewPath ok p) g
  obtain ⟨_,l,other⟩ := project c h (viewPath ok q) g
  change Image m K _ at r
  change Image m S _ at other
  cases r with
  | hide _ d => exact d.neK
  | k =>
    cases other with
    | hide _ d => exact d.neS
    | s =>
      obtain ⟨_,a,b⟩ := f.join l
      cases a with
      | cons e _ => cases e
      | refl => cases b with | cons e _ => cases e

def switch := extra (extra I I) (K ⬝ loop)

theorem pure : switch.Closed true :=
  extra_closed (extra_closed rfl rfl) ⟨trivial,loop_closed⟩

theorem choose (x : T) : Red (switch ⬝ x) (x ⬝ I ⬝ (K ⬝ loop)) :=
  (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ x) x from .single (.i rfl)).left _).left _))

theorem first : Red (switch ⬝ K) I := (choose K).trans (.single .k)
theorem second : Red (switch ⬝ (K ⬝ I)) (K ⬝ loop) :=
  (choose (K ⬝ I)).trans (.cons (.left .k) (.single (.i rfl)))

theorem hidden : Hidden (switch ⬝ (K ⬝ I)) := .inr ⟨_,second,loop_dark⟩

theorem makeExit (m : T) (first : Red (m ⬝ K) I)
    (second : Red (m ⬝ (K ⬝ I)) (K ⬝ loop)) : Exit (Unary.system m) Z loop := by
  let v : Term 4 := .param 0
  let R := Unary.system m
  have fork (t : T) (a : t = K ∨ t = K ⬝ I) :
      Step R (put Z ◇ v) (put (m ⬝ t) ◇ v) := by
    have mem : (put (m ⬝ t) ◇ .param (0 : Fin 1)) ∈ R.bodies 3 := by
      rw [Unary.rules]
      rcases a with rfl|rfl
      · exact .head _
      · exact .tail _ (.head _)
    have e := Step.fire (R := R) 3 (fun _ => v) mem
    change Step R (put Z ◇ v) (subst (fun _ : Fin 1 => v) (put (m ⬝ t) ◇ .param 0)) at e
    rw [subst,subst_put] at e
    exact e
  constructor
  · refine .cons (fork K (.inl rfl)) ((pair (ordinaryUnary m first) .refl).trans ?_)
    exact .single (.fire (R := R) 2 (fun _ => v) (r := iBody) (.head _))
  · refine .cons (fork (K ⬝ I) (.inr rfl)) ((pair (ordinaryUnary m second) .refl).trans ?_)
    let σ : Fin 2 → Term 4 := Fin.cases v (fun _ => put loop)
    exact .single (.fire (R := R) 0 σ (r := kBody) (.head _))

theorem unaryExit : Exit (Unary.system switch) Z loop := makeExit switch first second

theorem gateExit : Exit (gate switch) Z loop :=
  ⟨unaryExit.1.map id (fun e => Unary.refines e),unaryExit.2.map id (fun e => Unary.refines e)⟩

theorem gateStrict : Single (gate switch) ∧ ¬ Bare (gate switch) := by
  refine ⟨admits (ordinaryGate switch) gateExit true,?_⟩
  rintro ⟨t,_,p⟩
  exact noPeak pure hidden t (p _ (put_closed K)) (p _ (put_closed S))

theorem unaryStrict : Single (Unary.system switch) ∧ ¬ Bare (Unary.system switch) := by
  refine ⟨admits (ordinaryUnary switch) unaryExit true,?_⟩
  rintro ⟨t,c,p⟩
  exact gateStrict.2 ⟨t,c,fun x h => (p x h).map id (fun e => Unary.refines e)⟩

end Presentation.Choice.Splice.Strict
