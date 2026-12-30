import FirstBatch.VI.DetOneTapeRules

/-! # Fixed arithmetic syntax for the finite transition table -/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

namespace Machine
variable {A : Machine} {R : Reader} {n i q v : ℕ} {s u : A.State n}
  {x : Tape n} {t w : List (Fin n)} {b : Bool} {r : Row A.controls}

def PairNum (u : Env → ℕ × ℕ) :=
  Num (fun e => (u e).1) ∧ Num (fun e => (u e).2)

theorem pair_pick {p : Env → Prop} [∀ e, Decidable (p e)] {u v : Env → ℕ × ℕ}
    (h : Pred p) (a : PairNum u) (b : PairNum v) :
    PairNum (fun e => if p e then u e else v e) := by
  have fst := h.pick a.1 b.1
  have snd := h.pick a.2 b.2
  obtain ⟨u',hu⟩ := fst
  obtain ⟨v',hv⟩ := snd
  exact ⟨⟨u',fun e => by rw [hu]; by_cases h : p e <;> simp [h]⟩,
    ⟨v',fun e => by rw [hv]; by_cases h : p e <;> simp [h]⟩⟩

theorem invalid : PairNum (fun _ => (2,0)) := ⟨Num.k 2,Num.k 0⟩

variable {f : Env → Raw} {g j : Env → ℕ}

theorem fixed_test (A : Machine) (z : Fields f) (i : Num j) (b : Bool) (r : Row A.controls) :
    Pred (fun e => A.test e.length (j e) (f e) b r) := by
  have flag := (boolean_pred (i.eq (Num.k 0)).dec r.first).meet
    (boolean_pred (i.eq len).dec r.atEnd)
  have v := (z.1.eq (Num.k r.rule.source.val)).meet (view_pred A.work.radix_num z r.rule.see)
  by_cases h : r.rule.answer = none ∨ r.rule.answer = some b
  · exact (v.meet flag).equiv (fun _ => by simp [test,TapeMachine.Machine.valid,Row.flags,h])
  exact ⟨.val 0,.val 0,fun _ => by simp [test,h,Term.eval]⟩

theorem fixed_row (A : Machine) (z : Fields f) (i : Num j) (b : Bool) (r : Row A.controls) :
    PairNum (fun e => A.useRow e.length (j e) (f e) b r) := by
  unfold useRow
  apply pair_pick (A.fixed_test z i b r) _ invalid
  exact ⟨A.work.enc_num (A.work.step_fields z r.rule),Num.k _⟩

theorem fixed_select (A : Machine) (z : Fields f) (i : Num j) (b : Bool)
    (rs : List (Row A.controls)) (v : Num g) :
    PairNum (fun e => A.select e.length (j e) (f e) b rs (g e)) := by
  induction rs generalizing g with
  | nil => exact invalid
  | cons r rs ih =>
    simp only [select]
    exact pair_pick (v.eq (Num.k 0)) (A.fixed_row z i b r) (ih (v.sub (Num.k 1)))

theorem fixed (A : Machine) (b : Bool) : PairNum (fun e => A.dispatch e b) := by
  have r := A.work.radix_num
  have j := state.sub (Num.k 3)
  have p : Fields (fun e => Raw.unpack (A.work.radix e.length) e.here) :=
    ⟨((j.div r).div r).div r,((j.div r).div r).mod r,(j.div r).mod r,j.mod r⟩
  have z : Fields (fun _ => ⟨0,1,0,0⟩) := ⟨Num.k 0,Num.k 1,Num.k 0,Num.k 0⟩
  unfold dispatch
  apply pair_pick (state.eq (Num.k 0)) _ (A.fixed_select p (normal.2.2.2 0) b A.rows guess)
  exact ⟨A.work.enc_num z,Num.k 0⟩

structure Compiled (A : Machine) (R : Reader) : Prop where
  room : ∀ n, A.work.bound n ≤ R.shell.cap n
  choices : ∀ n, A.rows.length ≤ R.shell.branching n
  dest : ∀ (n i q v : ℕ) (b : Bool),
    R.dest n i q v b = (A.dispatch ((regs n q v).push i) b).1
  step : ∀ (n i q v : ℕ) (b : Bool), R.step n i q v b =
    if (A.dispatch ((regs n q v).push i) b).2 = 0 then i else min n (i+1)

theorem realize (A : Machine) : ∃ R, Compiled A R := by
  obtain ⟨u,hu⟩ := A.work.bound_poly
  obtain ⟨v,hv⟩ := Poly.konst A.rows.length
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := A.fixed true
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := A.fixed false
  refine ⟨⟨u,v,fun j => if j then a else c,fun j => if j then b else d⟩,
    fun n => Nat.le_trans (hu n) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right u 2)),
    hv,?_,?_⟩
  · intro n i q v j
    cases j
    · exact hc _
    · exact ha _
  intro n i q v j
  cases j <;> simp only [Reader.step,if_true,Bool.false_eq_true,if_false,hb,hd]

end Machine
end FirstBatch.VI.OneTape
