import FirstBatch.I.Upper
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Binary entropy in **bits**. The logarithm in Real.binEntropy is natural. -/
namespace FirstBatch.I
open Phase6B Phase6B.Semantic Phase6B.Triangle Phase6B.Volume Phase6B.Ports
open Phase6B.Boolean Phase6B.Explicit Phase6B.Eight Phase6B.Segments Phase7B
noncomputable section

def H₂ (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- A generating function bound for the exact Pascal volume in the archival proof. -/
theorem generating (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (volume m k : ℝ) * x^k ≤ (1+x)^m := by
  induction m generalizing k with
  | zero =>
    have e : volume 0 k = 1 := by
      induction k with
      | zero => exact vol_zero _
      | succ k ih => rw [accum,ih,Phase6B.Semantic.choose,Nat.add_zero]
    rw [e,Nat.cast_one,one_mul,pow_zero]
    exact pow_le_one₀ hx hx'
  | succ m ih =>
    cases k with
    | zero =>
      rw [vol_zero,Nat.cast_one,pow_zero,mul_one]
      exact one_le_pow₀ (by linarith)
    | succ k =>
      rw [pascal,Nat.cast_add,add_mul,pow_succ (1+x),mul_add,mul_one,add_comm ((1+x)^m)]
      exact add_le_add (by rw [pow_succ,← mul_assoc]; exact mul_le_mul_of_nonneg_right (ih k) hx)
        (ih (k+1))

theorem entropy_volume {p : ℝ} (hp : 0 < p) (small : p ≤ 1/2)
    {m k : ℕ} (hk : (k : ℝ) ≤ p * m) :
    Real.log (volume m k) ≤ m * Real.binEntropy p := by
  have hq : 0 < 1-p := by linarith
  have hr := div_pos hp hq
  have le : p/(1-p) ≤ 1 := (div_le_one hq).mpr (by linarith)
  have v : (0:ℝ) < volume m k := by exact_mod_cast (show 0 < volume m k from ball_pos m k)
  have a := Real.log_le_log (mul_pos v (pow_pos hr k)) (generating m k hr.le le)
  have eq : 1+p/(1-p) = (1-p)⁻¹ := by field_simp
  rw [Real.log_mul v.ne' (pow_pos hr k).ne',Real.log_pow,eq,Real.log_pow,Real.log_inv] at a
  have b := mul_le_mul_of_nonpos_right hk (Real.log_nonpos hr.le le)
  rw [Real.log_div hp.ne' hq.ne'] at a b
  rw [Real.binEntropy, Real.log_inv, Real.log_inv]
  linarith only [a,b]

private theorem block_big : (64:ℝ) ≤ block := by norm_num [block]

theorem entropy_constraints {p : ℝ} (hp : 0 < p) (one : p ≤ 1)
    (h : H₂ p + p < 1 / (8 * (block : ℝ))) :
    p < 1/64 ∧ 0 ≤ H₂ p := by
  have h0 : 0 ≤ H₂ p := div_nonneg (Real.binEntropy_nonneg hp.le one) (Real.log_nonneg (by norm_num))
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 64)
    (show (64:ℝ) ≤ 8 * block by linarith [block_big])
  exact ⟨by linarith, h0⟩

theorem entropy_records {p : ℝ} (hp : 0 < p) (one : p ≤ 1)
    (h : H₂ p + p < 1 / (8 * (block : ℝ))) {u k : ℕ}
    (hk : (k : ℝ) ≤ p * width u) :
    k ≤ 8*u ∧ volume (width u) k * 2^k ≤ 2^(8*u) := by
  obtain ⟨sp,hn⟩ := entropy_constraints hp one h
  have hC : (0:ℝ) < block := by linarith [block_big]
  have scale : (H₂ p + p) * width u ≤ 8*(u : ℝ) := by
    calc
      _ ≤ (1 / (8 * (block : ℝ))) * width u :=
        mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)
      _ = _ := by unfold width; push_cast; field_simp; ring
  have sum : (width u : ℝ)*H₂ p + k ≤ 8*(u : ℝ) := by linarith
  constructor
  · have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (width u)) hn
    exact_mod_cast (show (k : ℝ) ≤ 8*(u : ℝ) by linarith)
  · have hvol := entropy_volume hp (by linarith) hk
    have v : (0:ℝ) < volume (width u) k := by
      exact_mod_cast (show 0 < volume (width u) k from ball_pos ..)
    have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : H₂ p * Real.log 2 = Real.binEntropy p := div_mul_cancel₀ _ log2.ne'
    have z := mul_le_mul_of_nonneg_right sum log2.le
    rw [add_mul,mul_assoc,e] at z
    have bound : (volume (width u) k : ℝ)*2^k ≤ (2:ℝ)^(8*u) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul v.ne' (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact_mod_cast bound

variable {u p k : ℕ} {Q : Type}

/-- A stronger bound: the smaller threshold u ≥ 2 already suffices. -/
theorem corollary17 {κ : ℝ} (hp : 0 < κ) (one : κ ≤ 1)
    (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ))) (hk : (k : ℝ) ≤ κ * width u)
    (hu : 2 ≤ u) (pad : p < step)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) :
    (qs.length ≤ 2^(4*u) →
        2^(16*u) * (select (domain u p) (DataBudget G k)).length ≤ (domain u p).length) ∧
    ((∀ w, target w → DataBudget G k w) → 2^(lengthN u p / step) < qs.length) := by
  obtain ⟨le,w⟩ := entropy_records hp one entropy hk
  refine ⟨fun h => ?_,reread_lower hu pad G rel qs pool le w⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (show 16*u ≤ 24*u-13 by omega))) (finite_rereads hu G rel qs pool h le w)

theorem corollary17_display {κ : ℝ} (hp : 0 < κ) (one : κ ≤ 1)
    (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ))) (hk : (k : ℝ) ≤ κ * width u)
    (hu : 2 ≤ u)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) (size : qs.length ≤ 2^(4*u)) :
    ((select (domain u p) (DataBudget G k)).length : ℝ) / (domain u p).length ≤
      (2:ℝ) ^ (1 - 60 * (u : ℝ)) + (2:ℝ) ^ (6 + block - (24 - 64*κ) * (u : ℝ)) := by
  obtain ⟨le,w⟩ := entropy_records hp one entropy hk
  have b := finite_rereads hu G rel qs pool size le w
  let X := (select (domain u p) (DataBudget G k)).length
  let Y := (domain u p).length
  have pos : (0:ℝ) < Y := by exact_mod_cast (inhabited u p)
  have bound : (2:ℝ)^(24*u-13) * X ≤ (Y : ℝ) := by exact_mod_cast b
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ (2:ℝ)^(-((24*u-13 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      apply (div_le_div_iff₀ pos (by positivity)).mpr
      rw [one_mul,mul_comm]
      exact bound
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (by omega : 13 ≤ 24*u)]
      push_cast
      linarith [block_big,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) u)]

#print axioms entropy_records
#print axioms corollary17
#print axioms corollary17_display
end
end FirstBatch.I
