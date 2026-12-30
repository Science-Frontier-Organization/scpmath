import FirstBatch.VI.TwoWayReturn

/-! # One decrement sweep, including the zero, one-cell and end cases. -/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}

open Sweep (partialBits)
open Sweep (emptyLow at_current patched completed)

def diff (w a : ℕ) : Bits w := fun j =>
  if emptyLow a j.val then !(a.testBit j.val) else a.testBit j.val

theorem decrement {w a : ℕ} (h : 0 < a) : diff w a = Sweep.bin w (a-1) :=
  funext fun j => (Sweep.sub_digit h j.val).symm

def edge (A : Machine) (n : ℕ) : Fin (A.W n) :=
  ⟨A.W n-1,by have : 0 < A.W n := span_pos ..; omega⟩

variable (x : Tape n) (q : A.Config n) (i : Fin (n+1)) (d : Bits (A.W n)) (a : ℕ) (f : Bool)

def finish : S A n :=
  if a = 0 ∨ i.val = n then
    atHead q i (diff _ a) (edge A n) (.left false (some (bits x i.val)))
  else atHead q (headStep i .right) (diff _ a) (edge A n) (.left false none)

def cursor (j : Fin (A.W n)) : S A n :=
  atHead q i (partialBits d (diff _ a) j.val) j (.scan f (emptyLow a j.val))

theorem tick (j : Fin (A.W n)) (m : Mode) (u v : Motion)
    (eq : turn q.1 ((cursor q i d a f j).see x) f (emptyLow a j.val) =
      {keep q.1 m ((cursor q i d a f j).see x) u v with count := diff (A.W n) a j}) :
    Flow x (cursor q i d a f j)
      (atHead q (headStep i v) (partialBits d (diff _ a) (j.val+1)) (headStep j u) m) := by
  let s := cursor q i d a f j
  apply one (e := turn q.1 (s.see x) f (emptyLow a j.val))
  · exact fun z => by cases z.2
  · exact fun _ => .rfl
  · unfold s
    rw [eq]
    simp only [cursor,atHead,Cfg.go,Cfg.see,keep,stay,patched]

theorem scan_from (fit : a < 2^(A.W n)) (read : (if f then q.2.2.2 else d) = Sweep.bin _ a)
    (j : Fin (A.W n)) :
    Flow x (cursor q i d a f j) (finish x q i a) := by
  let V := (cursor q i d a f j).see x
  have data : (if f then V.cell.address else V.count) = a.testBit j.val := by
    have r := congrFun read j
    change (if f then q.2.2.2 j else partialBits d (diff _ a) j.val j) = _
    rw [at_current]
    cases f <;> exact r
  have right : V.cell.right = decide (j.val+1 = A.W n) := rfl
  have last : V.last = decide (i.val = n) := rfl
  by_cases h : j.val+1 = A.W n
  · have ej : j = edge A n := Fin.ext (by simp only [edge]; omega)
    have wrap := Sweep.zero_test fit
    have full : partialBits d (diff _ a) (j.val+1) = diff _ a := by rw [h,completed]
    have br : (emptyLow a j.val && !(a.testBit j.val)) = decide (a = 0) := by
      rw [←Sweep.emptyLow_step,h,wrap]
    rw [finish]
    by_cases e : a = 0 ∨ i.val = n
    · rw [if_pos e]
      have on : (decide (a = 0) || decide (i.val = n)) = true := by simpa using e
      have step := tick x q i d a f j (.left false (some (bits x i.val))) .stay .stay
        (by change turn q.1 V _ _ = _
            simp only [turn,data,right,h,decide_true,if_true,br,last,on]
            rfl)
      rw [full,headStep,headStep,ej] at step
      rwa [ej]
    · rw [if_neg e]
      have off : (decide (a = 0) || decide (i.val = n)) = false := by simp_all
      have step := tick x q i d a f j (.left false none) .stay .right
        (by change turn q.1 V _ _ = _
            simp only [turn,data,right,h,decide_true,if_true,br,last,off,Bool.false_eq_true,if_false]
            rfl)
      rw [full,show headStep j .stay = j from rfl,ej] at step
      rwa [ej]
  · have t : j.val+1 < A.W n := by have := j.isLt; omega
    have h' : (headStep j .right).val = j.val + 1 := Nat.min_eq_left (by omega)
    refine Flow.then_do ?_ (scan_from fit read (headStep j .right))
    have step := tick x q i d a f j (.scan f (emptyLow a (j.val+1))) .right .stay
      (by change turn q.1 V _ _ = _
          simp only [turn,data,right,h,decide_false,Bool.false_eq_true,if_false,Sweep.emptyLow_step]
          rfl)
    simpa only [cursor,h'] using step
termination_by A.W n - j.val
decreasing_by omega

theorem scan (fit : a < 2^(A.W n)) (read : (if f then q.2.2.2 else d) = Sweep.bin _ a) :
    Flow x (atHead q i d (origin A n) (.scan f true)) (finish x q i a) := by
  have g := scan_from x q i d a f fit read (origin A n)
  have z : partialBits d (diff _ a) 0 = d := by
    funext k
    simp [partialBits]
  simpa only [cursor,show (origin A n).val = 0 from rfl,Sweep.emptyLow_zero,z] using g

end FirstBatch.VI.Textbook.Shuttle
