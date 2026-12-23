import LowerGuard

/- A second presentation with ordinary numerical control words, exact fuel
   and no dependent casts. Out-of-range targets have no accepting continuations. -/
namespace Phase7B.Probe
open Uniform

def regs (n q v : Nat) : Env := ⟨n,q,v,fun _ => 0⟩
def Success (P : Program) {n : Nat} (x : Tape n) (t) :=
  (P.system n).Run x (P.system n).initial t

structure Rules where
  cap : Nat → Nat
  choices : Nat → Nat
  reads : (n : Nat) → Nat → Nat → List (Fin n)
  jump : {n : Nat} → Tape n → Nat → Nat → Nat

def ordinary (P : Program) : Rules where
  cap := P.cap
  choices := P.branching
  reads := fun n q v => P.guard.queries n (regs n q v)
  jump := fun {n} x q v =>
    let e := regs n q v
    (if P.guard.eval x e then P.yes else P.no).eval e

def flat (capacity branches : Nat → Nat) (f : Env → Action) : Rules where
  cap := capacity
  choices := branches
  reads := fun n q v => ask n (f (regs n q v)).atBit
  jump := fun {n} x q v => (f (regs n q v)).to x

variable {n : Nat} {x : Tape n} {q v i : Nat} {t : List (Fin n)} {P : Program}

inductive Goes (R : Rules) (x : Tape n) : Nat → Nat → List (Fin n) → Prop
  | done : Goes R x 0 1 []
  | go {i q v t} : q < R.cap n → live q → v < R.choices n →
      Goes R x i (R.jump x q v) t → Goes R x (i+1) q (R.reads n q v ++ t)

def Has (R : Rules) {n} (x : Tape n) (q : Nat) (t) := ∃ i, Goes R x i q t

theorem Goes.bounded {R : Rules} (h : Goes R x i q t) (r : 1<R.cap n) : q<R.cap n := by
  cases h with
  | done => exact r
  | go he => exact he

theorem Goes.not_two {R : Rules} (h : Goes R x i q t) : q≠2 := by
  cases h with
  | done => decide
  | go _ h => exact h.2

theorem count_macro {a : P.Q n} (h : P.Macro x a t) : Has (ordinary P) x a.val t := by
  induction h with
  | done => exact ⟨0,.done⟩
  | @go q v t ha _ ih =>
    obtain ⟨i,g⟩ := ih
    rw [P.trace_code]
    refine ⟨i+1,Goes.go (v:=v.val) q.isLt ha v.isLt ?_⟩
    let d := (ordinary P).jump x q.val v.val
    let dest := P.next n q v (P.guard.eval x (P.env n q v))
    change Goes _ _ _ dest.val _ at g
    have h : dest.val=d := by
      have a : d<P.cap n := by
        apply Classical.byContradiction
        intro no
        apply g.not_two
        change (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val=2
        rw [dif_neg no]
        rfl
      change (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val=d
      rw [dif_pos a]
    rw [h] at g
    exact g

theorem uncount (h : Goes (ordinary P) x i q t) (a : P.Q n) (e : a.val=q) :
    P.Macro x a t := by
  induction h generalizing a with
  | done =>
    rw [show a=P.yesState n from Fin.ext e]
    exact .done
  | @go i q v t _ l hv z ih =>
    let b : P.V n := ⟨v,hv⟩
    subst q
    change P.Macro x a (P.guard.queries n (P.env n a b) ++ t)
    rw [←P.trace_code]
    apply Program.Macro.go l
    apply ih
    let d := (ordinary P).jump x a.val v
    have lt : d < P.cap n := z.bounded (Nat.lt_trans (by decide) (P.room n))
    change (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val=d
    rw [dif_pos lt]

theorem counted (P : Program) (x : Tape n) (t) :
    Success P x t ↔ Has (ordinary P) x 0 t := by
  change (P.system n).Run x (.inl (P.start n)) t ↔ _
  rw [P.exact_trace]
  exact ⟨count_macro,fun h => uncount h.choose_spec _ rfl⟩

def Single (P : Program) := ∃ a, P.guard=.read a

theorem write_program {f : Env → Action} (h : Inst f) (u g : Nat) :
    ∃ P : Program, Single P ∧ P.power=u ∧ P.guesses=g ∧
       ordinary P=flat (fun n => (n+2)^(u+2)) (fun n => (n+2)^g) f := by
  obtain ⟨⟨a,ha⟩,hv⟩ := h
  obtain ⟨p,hp⟩ := hv true
  obtain ⟨q,hq⟩ := hv false
  refine ⟨⟨u,g,.read a,p,q⟩,⟨a,rfl⟩,rfl,rfl,?_⟩
  unfold ordinary flat
  congr 1
  · funext n j v
    simp only [Formula.queries,ha]
  · funext n x j v
    simp only [Formula.eval,ha,Action.to]
    cases bits x (f (regs n j v)).atBit
    · exact hq _
    · exact hp _

#print axioms counted
#print axioms write_program
end Phase7B.Probe
