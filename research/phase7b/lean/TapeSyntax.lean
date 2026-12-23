import TapeCode

namespace Phase7B.TapeMachine
open Probe Uniform

def Fields (f : Env → Raw) := Num (fun e => (f e).ctrl) ∧ Num (fun e => (f e).head) ∧
  Num (fun e => (f e).work) ∧ Num (fun e => (f e).addr)

variable {u v : Env → Nat} {b : Env → Bool} {f : Env → Raw}

theorem contains (a : Num u) (xs : List Nat) : Pred (fun e => u e∈xs) := by
  induction xs with
  | nil => exact ⟨.val 0,.val 0,fun _ => by simp [Term.eval]⟩
  | cons i xs ih =>
    exact ((a.eq (Num.k i)).neg.meet ih.neg).neg.equiv
      (fun e => by by_cases h : u e=i <;> simp [h])

theorem digit_num (a : Num u) (h : Num v) :
    Bit (fun e => digit (u e) (v e)) :=
  (((a.div h).mod (Num.k 2)).eq (Num.k 1)).dec

theorem replace_num (a : Num u) (h : Num v) (w : Bool) :
    Num (fun e => replaceBit (u e) (v e) w) :=
  (a.add ((Num.k w.toNat).mul h)).sub ((digit_num a h).toNat.mul h)

theorem adjust_num (r : Num u) (h : Num v) (d : Motion) :
    Num (fun e => adjust (u e) (v e) d) := by
  cases d with
  | stay => exact h
  | left => exact (h.eq (Num.k 1)).pick (Num.k 1) (h.div (Num.k 2))
  | right => exact (((Num.k 2).mul h).eq r).pick h ((Num.k 2).mul h)

theorem boolean_pred (h : Bit b) (v : Bool) : Pred (fun e => v=b e) := by
  cases v with
  | true => exact Pred.equiv h (fun _ => eq_comm)
  | false =>
    exact (Pred.neg h).equiv (fun e => by cases b e <;> simp)

theorem view_pred (r : Num u) (hf : Fields f) (t : View) :
    Pred (fun e => t=(f e).see (u e) e.length) := by
  obtain ⟨c,h,w,a⟩ := hf
  have left := (h.eq (Num.k 1)).dec
  have right := (((Num.k 2).mul h).eq r).dec
  have v := (boolean_pred (digit_num w h) t.work).meet
    ((boolean_pred (digit_num a h) t.address).meet
     ((boolean_pred (digit_num len h) t.lengthBit).meet
      ((boolean_pred left t.left).meet (boolean_pred right t.right))))
  apply v.equiv
  intro e
  cases t
  simp [Raw.see]

namespace Machine
variable (A : Machine)

theorem radix_num : Num (fun e => A.radix e.length) := by
  have z := (((len.add (Num.k 2)).high).mul (Num.k 2)).pow (A.multiplier+1)
  simpa only [A.radix_expr] using z

theorem enc_num (hf : Fields f) :
    Num (fun e => A.enc e.length (f e)) :=
  (contains hf.1 A.finalCodes).pick (Num.k 1)
    ((Num.k 3).add ((A.radix_num.mul ((A.radix_num.mul
      ((A.radix_num.mul hf.1).add hf.2.1)).add hf.2.2.1)).add hf.2.2.2))

theorem step_fields (hf : Fields f) (t : Rule A.controls) :
    Fields (fun e => (f e).step (A.radix e.length) t) :=
  ⟨Num.k _,adjust_num A.radix_num hf.2.1 _, replace_num hf.2.2.1 hf.2.1 _,
    replace_num hf.2.2.2 hf.2.1 _⟩

theorem check_fixed (addr : Num u) (q : Num v) (b : Option Bool) :
    Inst (fun e => checkAnswer e.length (u e) b (v e)) := by
  cases b with
  | none => exact Inst.skip len q
  | some y =>
    refine ⟨addr,fun j => ?_⟩
    by_cases h : j=y
    · simpa only [checkAnswer,if_pos h] using q
    · simpa only [checkAnswer,if_neg h] using Num.k 2

theorem fixed_rule (hf : Fields f) (t : Rule A.controls) :
    Inst (fun e => A.useRule e.length (f e) t) := by
  have p : Pred (fun e => A.valid e.length (f e) t) :=
    (hf.1.eq (Num.k t.source.val)).meet (view_pred A.radix_num hf t.see)
  exact Inst.pick p (check_fixed hf.2.2.2 (A.enc_num (A.step_fields hf t)) t.answer)
    (Inst.skip len (Num.k 2))

theorem fixed_select (hf : Fields f) (ls : List (Rule A.controls)) (k : Num v) :
    Inst (fun e => A.selectRule e.length (f e) ls (v e)) := by
  induction ls generalizing v with
  | nil => exact Inst.skip len (Num.k 2)
  | cons t ls ih =>
    simp only [selectRule]
    exact Inst.pick (k.eq (Num.k 0)) (A.fixed_rule hf t) (ih (k.sub (Num.k 1)))

theorem fixed : Inst A.action := by
  have r := A.radix_num
  have j := state.sub (Num.k 3)
  have p : Fields (fun e => Raw.unpack (A.radix e.length) e.here) :=
    ⟨((j.div r).div r).div r,((j.div r).div r).mod r,(j.div r).mod r,j.mod r⟩
  have z : Fields (fun _ => ⟨0,1,0,0⟩) := ⟨Num.k 0,Num.k 1,Num.k 0,Num.k 0⟩
  exact Inst.pick (state.eq (Num.k 0)) (Inst.skip len (A.enc_num z)) (A.fixed_select p A.rules guess)

#print axioms fixed
end Machine
end Phase7B.TapeMachine
