import FirstBatch.IV.PPPDiscrepancyClock

/-! # Lemma 5.3: discrepancy in the Poisson/Bernoulli slot construction

For each n a single law realizes all the estimates simultaneously. The
specific exponent 5 follows from the cutoff (log (n+2))² in (5.4). -/

namespace FirstBatch.IV.Poisson.Discrepancy
open MeasureTheory ProbabilityTheory PPP
open scoped NNReal ENNReal unitInterval
noncomputable section

variable {b k : ℕ} {p : ℝ}

def normConst (k : ℕ) : ℝ := totalConst k ^ (k:ℝ)⁻¹

lemma normConst_nonneg (k : ℕ) : 0 ≤ normConst k :=
  Real.rpow_nonneg (totalConst_nonneg k) _

/-- Equation (5.13) in the actual Lᵏ seminorm. -/
theorem lemma53_int (hb : 0 < b) (n : ℕ) (hk : 0 < k) :
    MemLp (T₁ b n) (k:ℝ≥0∞) (sample b n) ∧
    eLpNorm (T₁ b n) (k:ℝ≥0∞) (sample b n) ≤
      ENNReal.ofReal (normConst k * scale n ^ 5) := by
  obtain ⟨hi,he⟩ := T₁_moment hb n hk
  have hm : MemLp (T₁ b n) (k:ℝ≥0∞) (sample b n) :=
    positive_memLp (measurable_total _) (total_nonneg _) hk hi
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),
    ENNReal.toReal_natCast]
  have hn : ∀ ω, 0 ≤ T₁ b n ω := total_nonneg _
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (hn _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (hn ω) k)
    he (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq ?_
  rw [Real.mul_rpow (totalConst_nonneg k) (pow_nonneg (pow_nonneg (scale_nonneg n) _) _),
    Real.pow_rpow_inv_natCast (pow_nonneg (scale_nonneg n) _) hk.ne']
  rfl

/-- The same estimate for every real exponent p ≥ 1. The law of all slots
depends on b and n alone. -/
theorem lemma53 (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (T₁ b n) (ENNReal.ofReal p) (sample b n) ∧
    eLpNorm (T₁ b n) (ENNReal.ofReal p) (sample b n) ≤
      ENNReal.ofReal (normConst ⌈p⌉₊ * (1 + Real.log ((n:ℝ)+2)) ^ 5) := by
  have hk : 0 < ⌈p⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have hp' : ENNReal.ofReal p ≤ (⌈p⌉₊:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
  obtain ⟨hm,he⟩ := lemma53_int hb n hk
  exact ⟨hm.mono_exponent hp',
    (eLpNorm_le_eLpNorm_of_exponent_le hp' hm.aestronglyMeasurable).trans he⟩

end
end FirstBatch.IV.Poisson.Discrepancy
