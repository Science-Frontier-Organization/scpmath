import FirstBatch.VI.TwoWayScan

/-!
# Getting a length bit from the two end markers

The control does not inspect the binary length track. After each indexed
read the answer remains in the finite control. The decrement register can
therefore be reused to count all n input cells, with no extra work track.
-/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}

open Sweep (partialBits)
open Sweep (emptyLow at_current patched completed bin)

def targetCount (z : Bool) (a : ℕ) := if z then 0 else a+1

def carry (z : Bool) (a j : ℕ) := if z then false else emptyLow (a+1) j

theorem cell_add {a r : ℕ} {z u : Bool} (h : z = false → u = a.testBit r) :
    (if z then false else (carry z a r && u)) = carry z a (r+1) ∧
    (if z then false else if carry z a r then !u else u) = (targetCount z a).testBit r := by
  cases z with
  | true => simp [carry,targetCount]
  | false =>
    rw [h rfl]
    simp only [carry,targetCount,Bool.false_eq_true,if_false]
    exact ⟨(Sweep.carry a r).symm,(Sweep.add_digit a r).symm⟩

variable (x : Tape n) (q : A.Config n) (i : Fin (n+1)) (d : Bits (A.W n))
  (b z : Bool) (a : ℕ)

def sumCursor (j : Fin (A.W n)) : S A n :=
  atHead q i (partialBits d (bin _ (targetCount z a)) j.val) j (.charge b z (carry z a j.val))

theorem sum_tick (j : Fin (A.W n)) (m : Mode) (u : Motion)
    (eq : charge q.1 ((sumCursor q i d b z a j).see x) b z (carry z a j.val) =
      {keep q.1 m ((sumCursor q i d b z a j).see x) u with
        count := bin (A.W n) (targetCount z a) j}) :
    Flow x (sumCursor q i d b z a j)
      (atHead q i (partialBits d (bin _ (targetCount z a)) (j.val+1)) (headStep j u) m) := by
  let s := sumCursor q i d b z a j
  apply one (e := charge q.1 (s.see x) b z (carry z a j.val))
  · exact fun h => by cases h.2
  · exact fun _ => .rfl
  · unfold s
    rw [eq]
    simp only [sumCursor,atHead,Cfg.go,Cfg.see,keep,stay,patched]
    rfl

theorem charge_from (read : z = false → d = bin _ a) (j : Fin (A.W n)) :
    Flow x (sumCursor q i d b z a j) (atHead q i (bin _ (targetCount z a)) (edge A n) (.down b)) := by
  let V := (sumCursor q i d b z a j).see x
  have data : z = false → V.count = a.testBit j.val := by
    intro h
    change partialBits d (bin _ (targetCount z a)) j.val j = _
    rw [at_current,read h]
    rfl
  have right : V.cell.right = decide (j.val+1 = A.W n) := rfl
  obtain ⟨ha,hb⟩ := cell_add data
  by_cases h : j.val+1 = A.W n
  · have ej : j = edge A n := Fin.ext (by simp only [edge]; omega)
    have full : partialBits d (bin _ (targetCount z a)) (j.val+1) = bin _ (targetCount z a) := by
      rw [h,completed]
    have step := sum_tick x q i d b z a j (.down b) .stay
      (by change charge q.1 V _ _ _ = _
          simp only [charge,hb,right,h,decide_true,if_true]
          rfl)
    rw [full,show headStep j .stay = j from rfl,ej] at step
    rwa [ej]
  · have t : j.val+1 < A.W n := by have := j.isLt; omega
    have h' : (headStep j .right).val = j.val + 1 := Nat.min_eq_left (by omega)
    refine Flow.then_do ?_ (charge_from read (headStep j .right))
    have step := sum_tick x q i d b z a j (.charge b z (carry z a (j.val+1))) .right
      (by change charge q.1 V _ _ _ = _
          simp only [charge,ha,hb,right,h,decide_false,Bool.false_eq_true,if_false]
          rfl)
    simpa only [sumCursor,h'] using step
termination_by A.W n - j.val
decreasing_by omega

theorem charge_run (read : z = false → d = bin _ a) :
    Flow x (atHead q i d (origin A n) (.charge b z (!z)))
      (atHead q i (bin _ (targetCount z a)) (edge A n) (.down b)) := by
  have g := charge_from x q i d b z a read (origin A n)
  have eq : partialBits d (bin _ (targetCount z a)) 0 = d := by funext k; simp [partialBits]
  have start : carry z a 0 = !z := by cases z <;> simp [carry,Sweep.emptyLow_zero]
  simpa only [sumCursor,show (origin A n).val = 0 from rfl,start,eq] using g

end FirstBatch.VI.Textbook.Shuttle
