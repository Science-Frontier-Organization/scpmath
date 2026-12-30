import FirstBatch.VI.TwoWayControl

/-! # Rewind, head recovery, and preservation of the simulated tapes. -/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}

open Sweep (partialBits)

def origin (A : Machine) (n : ℕ) : Fin (A.W n) := ⟨0,span_pos ..⟩

def base (q : A.Config n) (d : Bits (A.W n)) (m : Mode) : S A n :=
  ⟨(q.1,m),q.2.1,q.2.2.1,q.2.2.2,fun _ => false,d,0⟩

def atHead (q : A.Config n) (i : Fin (n+1)) (d : Bits (A.W n)) (j : Fin (A.W n))
    (m : Mode) : S A n :=
  ⟨(q.1,m),j,q.2.2.1,q.2.2.2,fun k => decide (k = q.2.1),d,i⟩

def startMode (f : Bool) (a : Option Bool) : Mode := a.elim (.scan f true) (fun b => Mode.home b false)

variable (x : Tape n) (q : A.Config n) (i : Fin (n+1)) (d : Bits (A.W n))

theorem mark (live : ¬ A.accepts n q) :
    Flow x (base q d .entry) (atHead q 0 d q.2.1 (.left true none)) := by
  let p := base q d .entry
  apply one (e := {keep q.1 (.left true none) (p.see x) with mark := true})
  · exact fun h => live h.1
  · exact fun _ => .rfl
  · simp only [Cfg.go,keep,Cfg.see,atHead,p,base,stay,headStep]
    rfl

theorem toLeft (f : Bool) (a : Option Bool) (j : Fin (A.W n)) :
    Flow x (atHead q i d j (.left f a)) (atHead q i d (origin A n) (startMode f a)) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    let p := atHead q i d (origin A n) (.left f a)
    apply one (e := keep q.1 (startMode f a) (p.see x))
    · exact fun h => by cases h.2
    · intro e
      simp only [next,atHead,Cfg.see,p,origin,decide_true,if_true,startMode]
    · exact retained x p _ .stay .stay
  | succ j ih =>
    let p := atHead q i d ⟨j+1,hj⟩ (.left f a)
    refine Flow.then_do ?_ (ih (by omega))
    apply one (e := keep q.1 (.left f a) (p.see x) .left)
    · exact fun h => by cases h.2
    · intro e
      simp only [next,atHead,Cfg.see,p,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false]
    · exact retained x p _ .left .stay

theorem rewind (b r : Bool) :
    Flow x (atHead q i d (origin A n) (.home b r)) (atHead q 0 d (origin A n) (afterRewind b r)) := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    let p := atHead q 0 d (origin A n) (.home b r)
    apply one (e := keep q.1 (afterRewind b r) (p.see x))
    · exact fun h => by cases h.2
    · intro e
      simp only [next,atHead,Cfg.see,p,Fin.val_zero,decide_true,if_true]
    · exact retained x p _ .stay .stay
  | succ i ih =>
    let p := atHead q ⟨i+1,hi⟩ d (origin A n) (.home b r)
    refine Flow.then_do ?_ (ih (by omega))
    apply one (e := keep q.1 (.home b r) (p.see x) .stay .left)
    · exact fun h => by cases h.2
    · intro e
      simp only [next,atHead,Cfg.see,p,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false]
    · exact retained x p _ .stay .left

theorem findMark (b : Bool) (j : Fin (A.W n)) (h : j.val ≤ q.2.1.val) :
    Flow x (atHead q 0 d j (.seek b)) (base q d (.issue b)) := by
  by_cases a : j = q.2.1
  · subst j
    let p := atHead q 0 d q.2.1 (.seek b)
    apply one (e := {keep q.1 (.issue b) (p.see x) with mark := false})
    · exact fun z => by cases z.2
    · intro e
      simp only [next,atHead,Cfg.see,p,decide_true,if_true]
    · have eq : write (fun k => decide (k = q.2.1)) q.2.1 false = (fun _ => false) := by
        funext k
        by_cases b : k = q.2.1 <;> simp [write,b]
      simp only [Cfg.go,keep,Cfg.see,atHead,p,base,stay,headStep]
      congr 1
  have t : j.val < q.2.1.val := lt_of_le_of_ne h (mt Fin.ext a)
  have r : (headStep j .right).val = j.val+1 :=
    Nat.min_eq_left (by have := q.2.1.isLt; omega)
  let p := atHead q 0 d j (.seek b)
  refine Flow.then_do ?_ (findMark b (headStep j .right) (by omega))
  apply one (e := keep q.1 (.seek b) (p.see x) .right)
  · exact fun z => by cases z.2
  · intro e
    simp only [next,atHead,Cfg.see,p,a,decide_false,Bool.false_eq_true,if_false]
  · exact retained x p _ .right .stay
termination_by q.2.1.val - j.val
decreasing_by omega


end FirstBatch.VI.Textbook.Shuttle
