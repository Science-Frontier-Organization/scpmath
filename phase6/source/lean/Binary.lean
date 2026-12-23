import Guard
import Thrifty

/- State-preserving simulation on the full binary encoding of every Boolean
   constant-table instance. Actual walks may also use wrong addresses. -/
namespace Phase6B.Binary
open Classical Phase6B.Thrifty Phase6B.Guard Phase6B.Stack
noncomputable section
variable {V Q : Type}

structure Machine (Q V : Type) where
  start : Q → Prop
  goal : Q → Prop
  edge : Q → Gate V → (Gate V → Bool) → Bool → Q → Prop

variable (P : V → List V) (M : Machine Q V)

def physicalStep (f : V → Bool) (p q : Q) : Prop :=
  ∃ x a, Valid P x ∧ M.edge p x a (read P f a x) q

inductive Path (f : V → Bool) : Q → Q → Prop
  | refl {p} : Path f p p
  | cons {p q r} : physicalStep P M f p q → Path f q r → Path f p r

def accepted (f : V → Bool) :=
  ∃ s t, M.start s ∧ Path P M f s t ∧ M.goal t

def solves (z : V) := ∀ f, accepted P M f ↔ val P f (output P z)=true

def honest (z : V) :=
  ∀ f, val P f (output P z)=true →
    ∀ s u v t x a, M.start s → Path P M f s u → Valid P x →
    M.edge u x a (read P f a x) v → Path P M f v t → M.goal t →
    ∀ y ∈ kids P x, a y = val P f y

def logical : BP Q V where
  start := M.start
  goal := M.goal
  edge := fun p key guess ans q =>
    ∃ x a, Valid P x ∧ slot P a x=key ∧ guesses x=guess ∧
      M.edge p x a (table P ans a x) q

def predecessors (u v : V) := u ∈ P v

theorem cells (f : V → Bool) (a : Gate V → Bool) (x : Gate V) :
    table P (ans f (slot P a x)) a x = read P f a x := by
  have h := cell P f a x
  cases e : slot P a x <;> rw [e] at h <;> exact h

theorem paths {s t : Q} {f : V → Bool} :
    Path P M f s t ↔ Walks (logical P M) f s t := by
  constructor
  · intro phys
    induction phys with
    | refl => exact .refl
    | cons step _ ih =>
      obtain ⟨x,a,ok,h⟩ := step
      rw [← cells P f] at h
      exact .cons ⟨guesses x,x,a,ok,rfl,rfl,h⟩ ih
  · intro log
    induction log with
    | refl => exact .refl
    | cons step _ ih =>
      obtain ⟨_,x,a,ok,rfl,_,h⟩ := step
      rw [cells] at h
      exact .cons ⟨x,a,ok,h⟩ ih

theorem accepted_iff (f : V → Bool) : accepted P M f ↔ Accepts (logical P M) f := by
  constructor
  · rintro ⟨s,t,ini,h,fin⟩
    exact ⟨s,t,ini,(paths P M).mp h,fin⟩
  · rintro ⟨s,t,ini,h,fin⟩
    exact ⟨s,t,ini,(paths P M).mpr h,fin⟩

theorem lift_thrifty {z : V} (ok : honest P M z) :
    Thrifty (logical P M) (predecessors P) z := by
  intro f ft s u v t h name ini startReach step post fin
  obtain ⟨x,a,valid,act,guess,e⟩ := step
  have eq : table P (f h) a x = read P f a x := by
    have := cells P f a x
    rw [act] at this
    exact this
  rw [eq] at e
  have right := ok f (by rw [out,ft]) s u v t x a ini ((paths P M).mpr startReach)
    valid e ((paths P M).mpr post) fin
  rw [← guess]
  exact guard_true P act right

theorem exponential {z : V} {r : Nat} {A : Nat → Nat → V}
    (sf : solves P M z) (tr : honest P M z) (anc : Ancestors (predecessors P) z)
    (states : List Q) (sc : ∀ y, y ∈ states)
    (pos : 0 < r) (nd : ∀ i ≤ 64*r, Distinct (A i) (64*r))
    (expand : Expands (arcs (predecessors P)) (tag A) (64*r) r (64*r))
    (base : List V) (nb : base.Nodup) (bc : ∀ y, y≠z → y ∈ base) (no : z ∉ base)
    (nz : ∀ i < 64*r, ∀ j < 64*r, A i j ≠ z) :
    2^(17*r) < states.length := by
  have exact_on : ∀ f, Accepts (logical P M) f ↔ f z=true := by
    intro f
    rw [← accepted_iff,sf,out]
  exact Phase6B.Thrifty.exponential (fun f => (exact_on f).mp) (lift_thrifty P M tr)
    anc states sc pos nd expand base nb bc no nz (fun f => (exact_on f).mpr)

#print axioms paths
#print axioms accepted_iff
#print axioms lift_thrifty
#print axioms exponential

end
end Phase6B.Binary
