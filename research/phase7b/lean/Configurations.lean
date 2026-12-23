import Growth

/- From configurations to literal edges. A successful run carries a ghost list
   of *all* its queries. The step predicates cannot inspect that list. -/
namespace Phase7B

open Phase6B.Eight Phase6B.Segments Phase6B.Frequency Phase6B.Seeds
open Phase6B.Semantic

structure System (n : Nat) (S : Type) where
  initial : S
  final : S → Prop
  internal : S → S → Prop
  query : S → Fin n → Bool → S → Prop

namespace System
variable {n : Nat} {S : Type}

inductive Run (A : System n S) (x : Tape n) : S → List (Fin n) → Prop
 | done {a} : A.final a → Run A x a []
 | silent {a b t} : A.internal a b → Run A x b t → Run A x a t
 | probe {a b t i} : A.query a i (x i) b → Run A x b t → Run A x a (i::t)

def Accepts (A : System n S) (x : Tape n) := ∃ t, A.Run x A.initial t

def Correct (A : System n S) (f : Tape n → Prop) := ∀ x, A.Accepts x ↔ f x

def Bounded (A : System n S) (k : Nat) :=
  ∀ x, A.Accepts x → ∃ t, A.Run x A.initial t ∧ cost t ≤ k

def graph (A : System n S) : Graph (Fin n) (Option S) where
  start := some A.initial
  finish := none
  free := fun a b => match a,b with
    | some q, some r => A.internal q r
    | some q, none => A.final q
    | none, _ => False
  edge := fun a i b c => match a,c with
    | some q, some r => A.query q i b r
    | _, _ => False

variable {A : System n S} {x : Tape n} {a : S} {t : List (Fin n)}

theorem forward (h : A.Run x a t) :
    Reads A.graph x (some a) t none := by
  induction h with
  | done e => exact .free (q:=none) e (.stop _)
  | @silent a b t e _ ih => exact .free (q:=some b) e ih
  | @probe a b t i e _ ih => exact .test (q:=some b) e ih

def End (A : System n S) (x : Tape n) (q : Option S) (t : List (Fin n)) :=
  match q with
  | some a => A.Run x a t
  | none => t=[]

theorem backwards {p q : Option S} (h : Reads A.graph x p t q) (e : q=none) :
    End A x p t := by
  induction h with
  | stop a => subst a; exact rfl
  | @free p q r t h _ ih =>
    have s := ih e
    cases p with
    | none => exact False.elim h
    | some a =>
      cases q with
      | none =>
        change t=[] at s
        subst t
        exact Run.done h
      | some b => exact Run.silent (b:=b) h s
  | @test p q r t i h _ ih =>
    cases p with
    | none => exact False.elim h
    | some a =>
      cases q with
      | none => exact False.elim h
      | some b => exact Run.probe (b:=b) (i:=i) h (ih e)

theorem trace_iff (A : System n S) (x : Tape n) (a : S) (t) :
    A.Run x a t ↔ Reads A.graph x (some a) t none :=
  ⟨forward,fun h => backwards h rfl⟩

theorem accepted_iff (A : System n S) (x : Tape n) :
    A.Accepts x ↔ ∃ s, Walk A.graph x A.graph.start s A.graph.finish := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,to_walk (forward h)⟩
  · rintro ⟨_,h⟩
    obtain ⟨t,r⟩ := reads_of_walk h
    exact ⟨t,(trace_iff ..).mpr r⟩

theorem to_graph {f : Tape n → Prop} (ok : A.Correct f) (b : A.Bounded k)
    (states : List S) (pool : ∀ q, q∈states) :
    (liftPool states).length=states.length+1 ∧ (∀ q, q∈liftPool states) ∧
    Reliable A.graph f ∧ ∀ x, f x → Cheap A.graph k x := by
  refine ⟨pool_len states,pool_mem pool,?_,?_⟩
  · exact fun y s w => (ok y).mp ((accepted_iff ..).mpr ⟨s,w⟩)
  · intro y fy
    obtain ⟨u,r,e⟩ := b y ((ok y).mpr fy)
    exact ⟨u,forward r,e⟩

end System

/- This interface has no uniformity condition. It gives a stronger lower bound.
   Uniform machine descriptions below must supply their own concrete pools. -/
structure Family where
  State : Nat → Type
  system : ∀ n, System n (State n)
  states : ∀ n, List (State n)
  complete : ∀ n q, q ∈ states n
  small : Poly (fun n => (states n).length)

namespace Family
def language (A : Family) : Language := fun n => (A.system n).Accepts
def Limited (A : Family) (k : Nat → Nat) := ∀ n, (A.system n).Bounded (k n)

theorem compile (A : Family) (k : Nat → Nat) (b : A.Limited k) :
    SmallWitness A.language k := by
  refine ⟨_,A.small.add (Poly.konst 1),?_⟩
  intro n
  obtain ⟨e,p,r,t⟩ := System.to_graph (A:=(A.system n)) (f:=A.language n)
    (fun _ => Iff.rfl) (b n) (A.states n) (A.complete n)
  exact ⟨_,_,_,p,Nat.le_of_eq e,r,t⟩

theorem excludes (A : Family) (k : Nat → Nat) (b : A.Limited k)
    (h : ∃ N, ∀ n, N≤n → k n≤quota n) : A.language ≠ hard := by
  intro e
  exact nonuniform_lower k h (e ▸ A.compile k b)
end Family

/- Finite pool utilities used for machine registers and control. -/
def pairs {S T : Type} (A : List S) (B : List T) := A.flatMap fun a => B.map (Prod.mk a)
theorem pairs_len {S T : Type} (A : List S) (B : List T) :
    (pairs A B).length=A.length*B.length :=
  block_len A _ B.length (fun _ _ => List.length_map _)
theorem pairs_full {S T : Type} {A : List S} {B : List T}
    (ha : ∀ a, a∈A) (hb : ∀ b, b∈B) (p : S×T) : p∈pairs A B :=
  List.mem_flatMap.mpr ⟨p.1,ha _,List.mem_map.mpr ⟨p.2,hb _,rfl⟩⟩
theorem fins_full {n} (i : Fin n) : i∈List.finRange n := Phase6B.Windows.coord_mem i

#print axioms System.trace_iff
#print axioms System.to_graph
#print axioms Family.excludes
end Phase7B
