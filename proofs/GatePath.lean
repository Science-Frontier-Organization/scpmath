import Std
/- H1. Pair of binary paths, beginning at different source values and
   ending in the same artificial sentinel. Consecutive differences in
   each path form its code. The number of disagreements of these codes
   equals one plus twice the number of places needing a second input.
   This checks a pathwise statement, not the statistical assumptions. -/
namespace GatePath
abbrev Pair := Bool × Bool

def gap (p : Pair) : Nat := if p.1 = p.2 then 0 else 1

def jump (p q : Pair) : Nat :=
  if p.1 = p.2 ∧ q.1 ≠ q.2 then 1 else 0

def edge (p q : Pair) : Nat :=
  if (p.1 != q.1) = (p.2 != q.2) then 0 else 1

def oneInput (p q : Pair) : Prop :=
  ∃ f : Bool → Bool, f p.1 = q.1 ∧ f p.2 = q.2

theorem local_rule (p q : Pair) : oneInput p q ↔ jump p q = 0 := by
  constructor
  · rintro ⟨f,h,g⟩
    by_cases same : p.1 = p.2
    · have eq : q.1 = q.2 := h.symm.trans ((congrArg f same).trans g)
      simp [jump,eq]
    · simp [jump,same]
  · intro h
    refine ⟨fun x => if x = p.1 then q.1 else q.2, by simp, ?_⟩
    by_cases same : p.2 = p.1
    · have eq : q.1 = q.2 := by
        apply Classical.byContradiction
        intro bad
        simp [jump,same,bad] at h
      simp [eq]
    · simp [same]

theorem one (p q : Pair) : edge p q + gap q = gap p + 2 * jump p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨x,y⟩ := q
  cases a <;> cases b <;> cases x <;> cases y <;> decide

def distance (p : Pair) : List Pair → Nat
  | [] => edge p (false,false)
  | q :: l => edge p q + distance q l

def restarts (p : Pair) : List Pair → Nat
  | [] => 0
  | q :: l => jump p q + restarts q l

def pureChain (p : Pair) : List Pair → Prop
  | [] => True
  | q :: l => oneInput p q ∧ pureChain q l

theorem count (p : Pair) (l : List Pair) :
    distance p l = gap p + 2 * restarts p l := by
  induction l generalizing p with
  | nil =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> decide
  | cons q l ih =>
    rw [distance, restarts, ih]
    have := one p q
    omega

theorem pure_iff (p : Pair) (l : List Pair) :
    pureChain p l ↔ restarts p l = 0 := by
  induction l generalizing p with
  | nil => simp [pureChain,restarts]
  | cons q l ih =>
    rw [pureChain,restarts,local_rule,ih]
    omega

theorem formula (l : List Pair) :
    distance (false,true) l = 1 + 2 * restarts (false,true) l :=
  count (false,true) l

theorem neighbor (l : List Pair) :
    pureChain (false,true) l ↔ distance (false,true) l = 1 := by
  rw [formula,pure_iff]
  omega
end GatePath
#print axioms GatePath.local_rule
#print axioms GatePath.formula
#print axioms GatePath.neighbor
