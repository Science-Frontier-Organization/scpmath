import FirstBatch.VI.SweepLayout
import FirstBatch.VI.SweepBits

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}

def home (J : ℕ) (h : 0 < L) (r : R) (a : ℕ) (f : Bool) : State (Aux J) ((J+1)*L) :=
  ⟨(0,f),⟨0,Nat.mul_pos (Nat.succ_pos _) h⟩,weave J L r,bin _ a⟩

def lane (J i : ℕ) (o : Op) : Delta (Aux J) :=
  fun s w a _ =>
    if s.1.val = i then
      let y := o.tick s.2 w
      ((nextPhase s.1,y.1),y.2,a)
    else ((nextPhase s.1,s.2),w,a)

def raw (J : ℕ) (o : Op) : Delta (Aux J) :=
  fun s w a _ =>
    let y := o.tick s.2 a
    ((0,y.1),w,y.2)

def work (J i : ℕ) (o : Op) := pass (0,true) (lane J i o)
def address (J : ℕ) (o : Op) := pass (0,true) (raw J o)
def fill (J : ℕ) (copy : Bool) : Cmd (Aux J) :=
  pass (0,false) (fun s w _ lenBit => (s,w,copy && lenBit))

theorem lane_rule (hi : i ≤ J) (r : R) (a : ℕ) (o : Op) (ok : o = .sub → 0 < r i)
    (n : ℕ) (j : Fin ((J+1)*L)) :
    lane J i o (phase J j.val,o.flag (r i) (past J i j.val))
      (weave J L r j) (bin _ a j) (n.testBit j.val) =
    ((phase J (j.val+1),o.flag (r i) (past J i (j.val+1))),
       weave J L (Function.update r i (o.out (r i))) j,bin _ a j) := by
  have c := next_phase J j.val
  have e : (phase J j.val).val = j.val%(J+1) := rfl
  by_cases m : j.val%(J+1) = i
  · simp only [lane,e,m,if_true,c,past_step hi,past_target m,weave,
      Op.law _ _ _ ok]
    rw [m,Function.update_self]
  · simp only [lane,e,m,if_false,c,past_step hi,Nat.add_zero,weave,Function.update_of_ne m]

theorem run_work (hi : i ≤ J) (h : 0 < L) (x : Tape n) (r : R) (a : ℕ) (b : Bool)
    (o : Op) (ok : o = .sub → 0 < r i) :
    Run x (work J i o) (home J h r a b)
      (home J h (Function.update r i (o.out (r i))) a (o.flag (r i) L)) [] := by
  let g j := (phase J j,o.flag (r i) (past J i j))
  have v := pass_run (Nat.mul_pos (Nat.succ_pos _) h) x (0,b) (lane J i o)
    (weave J L r) (bin _ a) (weave J L (Function.update r i (o.out (r i)))) (bin _ a)
    g (lane_rule hi r a o ok n)
  simpa only [home,work,g,past_zero,past_end,first_phase,last_phase,Op.start] using v

theorem run_addr (J : ℕ) (h : 0 < L) (x : Tape n) (r : R) (a : ℕ) (b : Bool)
    (o : Op) (ok : o = .sub → 0 < a) :
    Run x (address J o) (home J h r a b)
      (home J h r (o.out a) (o.flag a ((J+1)*L))) [] := by
  let g j : Aux J := (0,o.flag a j)
  have v := pass_run (Nat.mul_pos (Nat.succ_pos _) h) x (0,b) (raw J o)
    (weave J L r) (bin _ a) (weave J L r) (bin _ (o.out a)) g (by
      intro j
      simp only [raw,g,bin,o.law a _ ok])
  simpa only [home,address,g,Op.start] using v

theorem run_fill (J : ℕ) (h : 0 < L) (x : Tape n) (r : R) (a : ℕ) (b c : Bool) :
    Run x (fill J c) (home J h r a b) (home J h r (if c then n else 0) false) [] := by
  apply pass_run (g:=fun _ => (0,false))
  intro j
  cases c <;> simp [bin,Nat.testBit_lt_two_pow (Nat.two_pow_pos _)]

#print axioms run_work
#print axioms run_addr
end FirstBatch.VI.Sweep
