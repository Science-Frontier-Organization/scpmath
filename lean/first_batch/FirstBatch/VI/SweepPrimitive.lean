import FirstBatch.VI.SweepJob

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

def flag (s : Aux J) (_ : View) := s.2
def again (s : Aux J) (_ : View) := !s.2

def increment (J i : ℕ) : Cmd (Aux J) :=
  work J i .add ⨾ .cond flag .fail idle

def decrement (J i : ℕ) : Cmd (Aux J) :=
  work J i .test ⨾ .cond flag (set (0,false)) (work J i .sub)

theorem exact_iff {c : Cmd (Aux J)} {p s : State (Aux J) ((J+1)*L)}
    {u : List (Fin n)} (v : Run x c p s u) (d : c.det = true) :
    Run x c p q t ↔ q = s ∧ t = u :=
  ⟨fun w => w.unique d v,fun ⟨e,f⟩ => e.symm ▸ f.symm ▸ v⟩

theorem test_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (a : ℕ) (b : Bool) (fit : r i < 2^L) :
    Run x (work J i .test) (home J h r a b) (home J h r a (decide (r i = 0))) [] := by
  simpa only [Op.out,Op.flag,zero_test fit,Function.update_eq_self]
    using run_work hi h x r a b .test (by simp)

theorem plus_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (a : ℕ) (b : Bool) (fit : r i+1 < 2^L) :
    Run x (work J i .add) (home J h r a b)
      (home J h (Function.update r i (r i+1)) a false) [] := by
  simpa [Op.out,Op.flag,zero_test fit] using run_work hi h x r a b .add (by simp)

theorem minus_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (a : ℕ) (b : Bool)
    (fit : r i < 2^L) (pos : 0 < r i) :
    Run x (work J i .sub) (home J h r a b)
      (home J h (Function.update r i (r i-1)) a false) [] := by
  simpa [Op.out,Op.flag,zero_test fit,Nat.ne_of_gt pos] using run_work hi h x r a b .sub (fun _ => pos)

theorem inc_iff (hi : i ≤ J) (fit : r i < 2^L) (b : Bool) :
    Run x (increment J i) (home J h r a b) q t ↔
      r i + 1 < 2^L ∧ q = home J h (Function.update r i (r i+1)) a false ∧ t = [] := by
  have v := run_work hi h x r a b .add (by simp)
  rw [increment,then_iff v rfl,cond_iff]
  by_cases e : r i + 1 < 2^L
  · simpa [home,flag,Op.out,Op.flag,zero_test e,e] using
      (exact_iff (q:=q) (t:=t) (idles x (home J h (Function.update r i (r i+1)) a false)) rfl)
  · simp only [Op.flag,overflow fit,flag,home,decide_eq_true (Nat.le_of_not_gt e),if_true,
      e,false_and]
    exact iff_false_intro (fun v => by cases v)

theorem dec_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (a : ℕ) (b : Bool) (fit : r i < 2^L) :
    Run x (decrement J i) (home J h r a b)
      (home J h (Function.update r i (r i-1)) a false) [] := by
  refine join (test_run hi h x a b fit) ?_
  by_cases z : r i = 0
  · refine .pos (by simp [flag,home,z]) ?_
    rw [show Function.update r i (r i - 1) = r by rw [Function.update_eq_self_iff,z]]
    exact reset x _ _
  · exact .neg (by simp [flag,home,z]) (minus_run hi h x _ _ fit (Nat.pos_of_ne_zero z))

theorem fits_address (J : ℕ) (fit : a < 2^L) : a < 2^((J+1)*L) :=
  Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem addr_test (J : ℕ) (h : 0 < L) (x : Tape n) (r : R) (b : Bool) (fit : a < 2^L) :
    Run x (address J .test) (home J h r a b)
      (home J h r a (decide (a = 0))) [] := by
  simpa only [Op.out,Op.flag,zero_test (fits_address J fit)]
    using run_addr J h x r a b .test (by simp)

theorem addr_plus (J : ℕ) (h : 0 < L) (x : Tape n) (r : R) (b : Bool) (fit : a+1 < 2^L) :
    Run x (address J .add) (home J h r a b) (home J h r (a+1) false) [] := by
  simpa [Op.out,Op.flag,zero_test (fits_address J fit)] using run_addr J h x r a b .add (by simp)

theorem addr_minus (J : ℕ) (h : 0 < L) (x : Tape n) (r : R) (b : Bool)
    (fit : a < 2^L) (pos : 0 < a) :
    Run x (address J .sub) (home J h r a b) (home J h r (a-1) false) [] := by
  simpa [Op.out,Op.flag,zero_test (fits_address J fit),Nat.ne_of_gt pos]
    using run_addr J h x r a b .sub (fun _ => pos)

#print axioms inc_iff
#print axioms dec_run
end FirstBatch.VI.Sweep
