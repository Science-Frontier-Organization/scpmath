import FirstBatch.IV.IndepOther
import FirstBatch.IV.LongClock
import FirstBatch.IV.Slots

/-! # A nonempty interior block with uniformly positive probability

Only one slot per row is needed for the test. This makes the geometric
decay independent of the number of pointer copies. -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot

variable {b n a u r i : ℕ} {R : ℝ} {P : FiniteLaw (State b)}

lemma arithmetic_sum (hau : a ≤ u) :
    ∑ i ∈ Ico a u, ((i:ℝ)-a) = ((u:ℝ)-a)*((u:ℝ)-a-1)/2 := by
  induction u, hau using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [sum_Ico_succ_top hu,ih,Nat.cast_succ]
    ring

lemma Block.test_sum (h : Block b a u) (hb : 0 < b) :
    1 ≤ ∑ i ∈ Ico a u, ((i:ℝ)-a)/u := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt h.order
  have h₁ : 4*(u:ℝ) ≤ (↑(u-a:ℕ):ℝ)^2 := by exact_mod_cast h.large hb
  rw [Nat.cast_sub h.order.le] at h₁
  rw [← sum_div,arithmetic_sum h.order.le,le_div_iff₀ hu]
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

lemma Block.test_probability (h : Block b a u) (hb : 0 < b) (ha : 0 < a) :
    ∏ i ∈ Ico a u, (a:ℝ)/i ≤ 1/2 := by
  calc
    _ ≤ ∏ i ∈ Ico a u, Real.exp (-(((i:ℝ)-a)/u)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i hi
      obtain ⟨hai,hiu⟩ := mem_Ico.mp hi
      have hi : 0 < (i:ℝ) := by exact_mod_cast ha.trans_le hai
      have h₁ : ((i:ℝ)-a)/u ≤ ((i:ℝ)-a)/i := by
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hai)) hi
          (by exact_mod_cast hiu.le)
      have h₂ : ((i:ℝ)-a)/i = 1-a/i := by rw [sub_div,div_self hi.ne']
      linarith [Real.add_one_le_exp (-(((i:ℝ)-a)/u))]
    _ ≤ Real.exp (-1) := by
      rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp]
      exact neg_le_neg (h.test_sum hb)
    _ ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

def first (hb : 0 < b) (i : ℕ) : Index b := (i-1,⟨0,hb⟩)

lemma first_row (hb : 0 < b) (hi : 0 < i) : (first hb i).1+1 = i := by
  simp [first, Nat.sub_add_cancel hi]

lemma first_valid (hb : 0 < b) (hi : i ∈ Ico a u) (hu : u ≤ n) (ha : 0 < a) :
    first hb i ∈ slots b n := by
  simp only [first,mem_slots]
  obtain ⟨_,_⟩ := mem_Ico.mp hi
  omega

def missBlock (a : ℕ) (x : Draw) := if pick x ∈ range a then (1:ℝ) else 0

def testBlock (hb : 0 < b) (a u : ℕ) (x : State b) :=
  ∏ i ∈ Ico a u, missBlock a (x (first hb i))

lemma test_nonneg (hb : 0 < b) (a u : ℕ) (x : State b) : 0 ≤ testBlock hb a u x :=
  prod_nonneg fun _ _ => by unfold missBlock; split <;> norm_num

lemma test_factor (h : Coupled b n R P) (hb : 0 < b) (ha : 0 < a) (hu : u ≤ n)
    (g : State b → ℝ)
    (hg : ∀ x y, (∀ s ∈ slots b n, u ≤ s.1+1 → x s = y s) → g x = g y) :
    P.avg (fun x => testBlock hb a u x * g x) =
      (∏ i ∈ Ico a u, (a:ℝ)/i) * P.avg g := by
  have hi : Set.InjOn (first hb) (Ico a u) := by
    intro i hi j hj he
    rw [← first_row hb (ha.trans_le (mem_Ico.mp hi).1),
      ← first_row hb (ha.trans_le (mem_Ico.mp hj).1),he]
  have hg' (i) (hi : i ∈ Ico a u) (x y : State b)
      (he : ∀ j ∈ slots b n, j ≠ first hb i → x j = y j) : g x = g y := by
    apply hg
    intro s hs hs'
    apply he s hs
    rintro rfl
    rw [first_row hb (ha.trans_le (mem_Ico.mp hi).1)] at hs'
    exact not_le_of_gt (mem_Ico.mp hi).2 hs'
  unfold testBlock
  rw [h.factor_multiple (∅,0) _ _ hi (fun _ hi => first_valid hb hi hu ha)
    (fun _ => missBlock a) g hg']
  apply congrArg (· * P.avg g)
  refine prod_congr rfl fun i hi => ?_
  have h₁ := (mem_Ico.mp hi).1
  have he := first_row hb (ha.trans_le h₁)
  have h₂ : range a ⊆ range ((first hb i).1+1) := by rw [he]; exact range_mono h₁
  exact (slot_short R (first hb i) _ h₂).trans (by rw [he,rate,card_range])

end
end FirstBatch.IV.ClockGrid
