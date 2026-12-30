import FirstBatch.VI.TwoWayTally

/-! # Count to the input end, then return to the marked work cell. -/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}

open Sweep (partialBits)
open Sweep (bin)
variable (x : Tape n) (q : A.Config n) (i : Fin (n+1)) (d : Bits (A.W n)) (b : Bool)

def afterPass : S A n :=
  if i.val=n then atHead q i d (origin A n) (.home b true)
  else atHead q (headStep i .right) d (origin A n) (.charge b false true)

theorem down (j : Fin (A.W n)) :
    Flow x (atHead q i d j (.down b)) (afterPass q i d b) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    let p := atHead q i d (origin A n) (.down b)
    rw [afterPass]
    split
    · rename_i h
      apply one (e := keep q.1 (.home b true) (p.see x))
      · exact fun z => by cases z.2
      · intro e
        simp only [next,atHead,Cfg.see,p,origin,h,decide_true,if_true]
      · exact retained x p _ .stay .stay
    · rename_i h
      apply one (e := keep q.1 (.charge b false true) (p.see x) .stay .right)
      · exact fun z => by cases z.2
      · intro e
        simp only [next,atHead,Cfg.see,p,origin,h,decide_true,if_true,decide_false,
          Bool.false_eq_true,if_false]
      · exact retained x p _ .stay .right
  | succ j ih =>
    let p := atHead q i d ⟨j+1,hj⟩ (.down b)
    refine Flow.then_do ?_ (ih (by omega))
    apply one (e := keep q.1 (.down b) (p.see x) .left)
    · exact fun z => by cases z.2
    · intro e
      simp only [next,atHead,Cfg.see,p,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false]
    · exact retained x p _ .left .stay

theorem tally (i : Fin (n+1)) :
    Flow x (atHead q i (bin _ i.val) (edge A n) (.down b))
      (base q (bin _ n) (.issue b)) := by
  refine Flow.then_do (down x q i (bin _ i.val) b (edge A n)) ?_
  rw [afterPass]
  by_cases t : i.val = n
  · rw [if_pos t,t]
    exact (rewind x q i _ b true).then_do (findMark x q _ b _ (Nat.zero_le _))
  · rw [if_neg t]
    have e : (headStep i .right).val = i.val + 1 :=
      Nat.min_eq_left (by have := i.isLt; omega)
    refine Flow.then_do (charge_run x q (headStep i .right) _ b false i.val (fun _ => rfl)) ?_
    have w := tally (headStep i .right)
    rw [e] at w
    exact w
termination_by n - i.val
decreasing_by have := i.isLt; omega

theorem countLength :
    Flow x (atHead q 0 d (origin A n) (.charge b true false))
      (base q (bin _ n) (.issue b)) :=
  (charge_run x q 0 d b true 0 (by simp)).then_do (tally x q b 0)

theorem restore (j : Fin (A.W n)) :
    Flow x (atHead q i d j (.left false (some b))) (base q (bin _ n) (.issue b)) :=
  (toLeft x q i d false (some b) j).then_do
    ((rewind x q i d b false).then_do (countLength x q d b))

#print axioms countLength

end FirstBatch.VI.Textbook.Shuttle
