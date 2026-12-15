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

/-- At either arity, a displayed record has an ordinary reduct with
    a partial S head. This excludes every proper subtree of the marker, even K K. -/
theorem Shows.partialS (h : Shows p s t) : ∃ u v, Red t (S ⬝ u ⬝ v) := by
  have head {z a b : T} (r : Red z (S ⬝ a ⬝ b)) (g : Inert.Path (choices p) z t) :
      ∃ u v, Red t (S ⬝ u ⬝ v) := by
    obtain ⟨_,m,w⟩ := commute r g
    obtain ⟨_,_,rfl,_⟩ := splitS m
    exact ⟨_,_,w⟩
  obtain ⟨z,q,x,r,g | g⟩ := h
  · obtain ⟨_,_,f⟩ := partial_stage p s q
    exact head (r.trans f) g
  · exact head ((r.left x).trans (bracket p s q x)) g

theorem no_link (h : Shows p s t) (l : Link t) : False := by
  obtain ⟨_,_,w⟩ := h.partialS
  rcases l with rfl | ⟨n,rfl⟩
  · cases normal_K.red w
  · have eq := (payload_normal n).red w
    cases n <;> cases eq

theorem no_partial_K (h : Shows p s (K ⬝ x)) : False := by
  obtain ⟨_,_,w⟩ := h.partialS
  obtain ⟨_,e,_⟩ := splitK (ds := []) (Inert.ordinary w)
  cases e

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

/-- A finite mixed path from a one-input bracket to an ordinary reduct of t. -/
def OneInput (p : Plan) (s : List Bool) (t : T) :=
  ∃ q x, ∃ z, Red t z ∧
    Inert.Path (choices p) (crown (arm p s q x false) (arm p s q x true)) z

/-- Plans and choice relations can differ. Join only the ordinary paths
    from the shared tree, then recover the two pure states. -/
theorem OneInput.compare {r : Plan} {u : List Bool} (f : OneInput p s t) (g : OneInput r u t) :
    Conv (stateWord p s) (stateWord r u) := by
  obtain ⟨_,_,_,a,b⟩ := f
  obtain ⟨_,_,_,c,d⟩ := g
  obtain ⟨_,m,n⟩ := a.join c
  exact ⟨_,recover (b.trans (Inert.ordinary m)),recover (d.trans (Inert.ordinary n))⟩

private theorem oneBound (r : Rare p) (t : T) :
    ∃ N, ∀ s, OneInput p s t → s.length < N := by
  by_cases h : ∃ u, OneInput p u t
  · obtain ⟨u,g⟩ := h
    obtain ⟨N,e⟩ := r (stateWord p u)
    exact ⟨N,fun _ f => e _ (f.compare g)⟩
  · exact ⟨0,fun s f => False.elim (h ⟨s,f⟩)⟩

private theorem reveal {q : T} (r : Red a (stage p s q))
    (g : Inert.Path (choices p) (a ⬝ x) t) : OneInput p s t := by
  obtain ⟨z,b,c⟩ := commute ((r.left x).trans (bracket p s q x)) g
  exact ⟨q,x,z,c,b⟩

/-- For the zero-input case supply I to both ends. This leaves just one
    protected address to analyse, independently of the saved inputs. -/
theorem length_bound_of (a : ∃ N, ∀ s, OneInput p s (t ⬝ I) → s.length < N)
    (b : ∃ N, ∀ s, OneInput p s t → s.length < N) :
    ∃ N, ∀ s, Shows p s t → s.length < N := by
  obtain ⟨n,e⟩ := a
  obtain ⟨m,f⟩ := b
  refine ⟨max n m,?_⟩
  rintro s ⟨a,q,x,g,k | k⟩
  · exact Nat.lt_of_lt_of_le (e s (reveal g (k.map (· ⬝ I) (fun u => .left u))))
      (Nat.le_max_left ..)
  · exact Nat.lt_of_lt_of_le (f s (reveal g k)) (Nat.le_max_right ..)

theorem length_bound (r : Rare p) (t : T) :
    ∃ N, ∀ s, Shows p s t → s.length < N :=
  length_bound_of (oneBound r _) (oneBound r _)

end Terminal
