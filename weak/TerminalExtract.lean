import TerminalProgram
import TerminalFactor

/-! A stopped record exposes an ordinary conversion class at a fixed
    address. Competing reductions may still occur in its other fields. -/
namespace Terminal
open WeakCL T

def Link (x : T) := x = K ∨ ∃ n, x = payload n

def Shows (p : Plan) (s : List Bool) (t : T) :=
  ∃ a q x, Red a (stage p s q) ∧
    (Inert.Path (choices p) a t ∨ Inert.Path (choices p) (a ⬝ x) t)

variable {p : Plan} {s : List Bool} {ds : List T} {a b x y t : T}

private theorem splitS (r : Inert.Path ds (S ⬝ a ⬝ b) t) :
    ∃ u v, t = S ⬝ u ⬝ v ∧ Inert.Path ds a u ∧ Inert.Path ds b v := by
  generalize e : S ⬝ a ⬝ b = f at r
  induction r generalizing a b with
  | refl => exact ⟨a,b,e.symm,.refl,.refl⟩
  | cons g _ ih =>
    cases e
    cases g with
    | left h =>
      cases h with
      | left h => cases h
      | right h =>
        obtain ⟨_,_,k,q,r⟩ := ih rfl
        exact ⟨_,_,k,.cons h q,r⟩
    | right h =>
      obtain ⟨_,_,k,q,r⟩ := ih rfl
      exact ⟨_,_,k,q,.cons h r⟩

private theorem splitK (r : Inert.Path ds (K ⬝ a) t) :
    ∃ u, t = K ⬝ u ∧ Inert.Path ds a u := by
  generalize e : K ⬝ a = f at r
  induction r generalizing a with
  | refl => exact ⟨a,e.symm,.refl⟩
  | cons g _ ih =>
    cases e
    cases g with
    | left h => cases h
    | right h =>
      obtain ⟨_,k,q⟩ := ih rfl
      exact ⟨_,k,.cons h q⟩

private theorem excludes (r : Red x (S ⬝ a ⬝ b)) (g : Inert.Path ds x t)
    (l : Link t) : False := by
  obtain ⟨_,m,u⟩ := commute r g
  obtain ⟨_,_,e,_⟩ := splitS m
  rcases l with rfl | ⟨n,rfl⟩
  · cases (normal_K.red u).trans e
  · have k := ((payload_normal n).red u).trans e
    cases n <;> cases k

theorem no_link (h : Shows p s t) (l : Link t) : False := by
  obtain ⟨a,q,x,r,g | g⟩ := h
  · obtain ⟨_,_,f⟩ := partial_stage p s q
    exact excludes (r.trans f) g l
  · exact excludes ((r.left x).trans (bracket p s q x)) g l

private theorem pureRed (r : Inert.Path ds x y) (c : x.Closed true) : Red x y := by
  induction r with
  | refl => exact .refl
  | cons e _ ih =>
    obtain ⟨f,d⟩ := Inert.pureStep e c
    exact .cons f (ih d)

private def saved : T → T
  | S ⬝ _ ⬝ (S ⬝ (S ⬝ _ ⬝ (S ⬝ _ ⬝ (K ⬝ w))) ⬝ _) => w
  | _ => K

private theorem recover {q x : T}
    (g : Inert.Path ds (crown (arm p s q x false) (arm p s q x true)) t) :
    Red (stateWord p s) (saved t) := by
  obtain ⟨_,_,rfl,_,m⟩ := splitS g
  obtain ⟨_,_,rfl,n,_⟩ := splitS m
  obtain ⟨_,_,rfl,_,i⟩ := splitS n
  obtain ⟨_,_,rfl,_,j⟩ := splitS i
  obtain ⟨_,rfl,r⟩ := splitK j
  exact pureRed r (state_closed p s)

/-- Any two one-input records reaching the same tree have convertible
    ordinary states. Join only the ordinary paths from the shared tree. -/
private def OneInput (p : Plan) (s : List Bool) (t : T) :=
  ∃ q x, ∃ z, Red t z ∧
    Inert.Path (choices p) (crown (arm p s q x false) (arm p s q x true)) z

private theorem compare {u : List Bool} (f : OneInput p s t) (g : OneInput p u t) :
    Conv (stateWord p s) (stateWord p u) := by
  obtain ⟨_,_,_,a,b⟩ := f
  obtain ⟨_,_,_,c,d⟩ := g
  obtain ⟨_,m,n⟩ := a.join c
  exact ⟨_,recover (b.trans (Inert.ordinary m)),recover (d.trans (Inert.ordinary n))⟩

private theorem oneBound (r : Rare p) (t : T) :
    ∃ N, ∀ s, OneInput p s t → s.length < N := by
  by_cases h : ∃ u, OneInput p u t
  · obtain ⟨u,g⟩ := h
    obtain ⟨N,e⟩ := r (stateWord p u)
    exact ⟨N,fun _ f => e _ (compare f g)⟩
  · exact ⟨0,fun s f => False.elim (h ⟨s,f⟩)⟩

private theorem reveal {q : T} (r : Red a (stage p s q))
    (g : Inert.Path (choices p) (a ⬝ x) t) : OneInput p s t := by
  obtain ⟨z,b,c⟩ := commute ((r.left x).trans (bracket p s q x)) g
  exact ⟨q,x,z,c,b⟩

/-- For the zero-input case supply I to both ends. This leaves just one
    protected address to analyse, independently of the saved inputs. -/
theorem length_bound (r : Rare p) (t : T) :
    ∃ N, ∀ s, Shows p s t → s.length < N := by
  obtain ⟨n,e⟩ := oneBound r (t ⬝ I)
  obtain ⟨m,f⟩ := oneBound r t
  refine ⟨max n m,?_⟩
  rintro s ⟨a,q,x,g,k | k⟩
  · exact Nat.lt_of_lt_of_le (e s (reveal g (k.map (· ⬝ I) (fun u => .left u))))
      (Nat.le_max_left ..)
  · exact Nat.lt_of_lt_of_le (f s (reveal g k)) (Nat.le_max_right ..)

end Terminal
