import FirstBatch.IV.HistoryMean
import Mathlib.Data.Nat.Choose.Sum

namespace FirstBatch.IV.Checks
open Finset

/-! Exact mean of the leaf count at all finite sizes, obtained by solving
the mean recurrence. This also proves the binomial check used by the audit. -/

open MeasureTheory
noncomputable section

def coeff (b k : ℕ) := (b:ℝ)^k / k.factorial

def poly (b n : ℕ) := ∑ k ∈ range (n+1), (n.choose k:ℝ) * coeff b k

lemma poly_extend (b : ℕ) {m n : ℕ} (le : m ≤ n) :
    poly b m = ∑ k ∈ range (n+1), (m.choose k:ℝ) * coeff b k := by
  unfold poly
  refine sum_subset (range_mono (Nat.succ_le_succ le)) ?_
  intro k _ hk
  rw [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : m < k),Nat.cast_zero,zero_mul]

lemma hockey (n k : ℕ) :
    (∑ i ∈ range (n+1), (i.choose k:ℝ)) = (n+1).choose (k+1) := by
  induction n with
  | zero => simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ (n+1) k,Nat.cast_add,add_comm]

lemma partial_poly (b n : ℕ) :
    (∑ i ∈ range (n+1), poly b i) =
      ∑ k ∈ range (n+1), ((n+1).choose (k+1):ℝ) * coeff b k := by
  rw [sum_congr rfl (fun i hi => poly_extend b (Nat.le_of_lt_succ (mem_range.mp hi))),
    sum_comm]
  exact sum_congr rfl fun k _ => by rw [←sum_mul,hockey]

lemma increment (b n : ℕ) :
    poly b (n+1) - poly b n =
      ∑ k ∈ range (n+1), (n.choose k:ℝ) * coeff b (k+1) := by
  rw [poly_extend b (Nat.le_succ n),poly,sum_range_succ',sum_range_succ'
    (fun k => (n.choose k:ℝ) * coeff b k)]
  simp only [Nat.choose_zero_right,add_sub_add_right_eq_sub,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,add_sub_cancel_right]

theorem poly_recurrence (b n : ℕ) :
    ((n:ℝ)+1) * (poly b (n+1) - poly b n) =
      b * ∑ i ∈ range (n+1), poly b i := by
  rw [increment,partial_poly,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  have h : ((n:ℝ)+1) * n.choose k = ((n+1).choose (k+1):ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq n k
  rw [←mul_assoc,h,coeff,coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
  ring

theorem exact_mean (b n : ℕ) : meanX b n = poly b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [mean_zero,poly,coeff]
    | succ n =>
      have h := mean_recurrence b n
      rw [ih n (by omega),sum_congr rfl (fun i hi => ih i (mem_range.mp hi)),
          ←poly_recurrence] at h
      exact sub_left_inj.mp (mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) h)

theorem audit_mean (b n : ℕ) :
    (moment b n 1:ℝ) / (n.factorial:ℝ)^b =
      ∑ j ∈ range (n+1), (n.choose j:ℝ) * (b:ℝ)^j / j.factorial := by
  rw [←raw_moment]
  simp only [pow_one]
  rw [show (∫ ω, (adder (history ω) n : ℝ) ∂pointerLaw b) = meanX b n from rfl,
    exact_mean,poly]
  simp only [coeff,mul_div_assoc]

#print axioms audit_mean
end
end FirstBatch.IV.Checks
