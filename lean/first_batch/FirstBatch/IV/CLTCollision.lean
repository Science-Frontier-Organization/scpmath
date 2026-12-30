import FirstBatch.IV.CLTCollisionAverage
import FirstBatch.IV.CLTCollisionMoment

/-! # IV Lemma 5.6. Endpoint collisions in the continuous Poisson model

The cutoff is exactly log(n+2)². For every finite real p ≥ 1 the same
fifth power of 1 + log(n+2) suffices, with a constant depending on b,p.
The process and the cloud do not depend on p.
-/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section

def cost {Ω : Type*} (A : ℕ → Ω → Cloud) (b n : ℕ) (ω : Ω) : ℝ :=
  J b n (Discrepancy.cutoff n) (A (horizon b n) ω)

def momentFactor (b k : ℕ) := 4^k * colourConst b k

def factor (b k : ℕ) := momentFactor b k ^ (k:ℝ)⁻¹

lemma momentFactor_nonneg (b k : ℕ) : 0 ≤ momentFactor b k :=
  mul_nonneg (by positivity) (colour_nonneg ..)

lemma factor_nonneg (b k : ℕ) : 0 ≤ factor b k :=
  Real.rpow_nonneg (momentFactor_nonneg ..) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {b k : ℕ} {p : ℝ}

omit [MeasurableSpace Ω] in
lemma cost_nonneg (A : ℕ → Ω → Cloud) (b n : ℕ) (ω : Ω) : 0 ≤ cost A b n ω :=
  Nat.cast_nonneg _

omit [IsProbabilityMeasure P] in
lemma cost_measurable (h : Process P A volume) (b n : ℕ) :
    Measurable (cost A b n) := by
  change Measurable ((fun d : ℕ => (d:ℝ)) ∘ fun ω => J b n (Discrepancy.cutoff n) (A (horizon b n) ω))
  apply (measurable_of_countable (fun d : ℕ => (d:ℝ))).comp
  unfold J
  apply Finset.measurable_sum
  intro i _
  exact (measurable_of_countable (fun d : ℕ => d.choose 2)).comp
    (h.count_measurable (incident_measurable ..) (incident_triangle ..))

theorem moment (h : Process P A volume) (hb : 0 < b) (n : ℕ) (hk : 0 < k) :
    Integrable (fun ω => cost A b n ω ^ k) P ∧
    (∫ ω, cost A b n ω ^ k ∂P) ≤ momentFactor b k * (scale n ^ 5)^k := by
  let X := fun (S : Finset (Cell n)) ω =>
    mass n * coloured b (Discrepancy.cutoff n) S (A (horizon b n) ω) ^ k
  let Y := fun ω => 4^k * ∑ S ∈ colours n, X S ω
  have h₀ (ω) : cost A b n ω ^ k ≤ Y ω := averaged_power ..
  have hi (S) : Integrable (X S) P := ((single_colour h hb hk S).1).const_mul _
  have hy : Integrable Y P := (integrable_finset_sum _ (fun S _ => hi S)).const_mul _
  have hu : Integrable (fun ω => cost A b n ω ^ k) P := by
    apply hy.mono' ((cost_measurable h b n).pow_const k).aestronglyMeasurable
    exact ae_of_all P fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (cost_nonneg ..) _)]
      exact h₀ ω
  refine ⟨hu,(integral_mono hu hy h₀).trans ?_⟩
  rw [show Y = fun ω => 4^k * ∑ S ∈ colours n, X S ω from rfl,integral_const_mul,
    integral_finset_sum _ (fun S _ => hi S),momentFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ colours n, mass n * (colourConst b k * (scale n ^ 5)^k) := by
      apply sum_le_sum
      intro S _
      rw [show X S = fun ω => mass n *
        coloured b (Discrepancy.cutoff n) S (A (horizon b n) ω) ^ k from rfl,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (single_colour h hb hk S).2 (mass_pos n).le
    _ = _ := by rw [← sum_mul,mass_total,one_mul]

theorem lemma56_int (h : Process P A volume) (hb : 0 < b) (n : ℕ) (hk : 0 < k) :
    MemLp (cost A b n) (k:ℝ≥0∞) P ∧
    eLpNorm (cost A b n) (k:ℝ≥0∞) P ≤ ENNReal.ofReal (factor b k * scale n ^ 5) := by
  obtain ⟨hi,he⟩ := moment h hb n hk
  have hm := PPP.positive_memLp (cost_measurable h b n) (cost_nonneg A b n) hk hi
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (cost_nonneg ..)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (cost_nonneg A b n ω) k)
    he (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq ?_
  rw [Real.mul_rpow (momentFactor_nonneg b k) (pow_nonneg (pow_nonneg (scale_nonneg n) _) _),
    Real.pow_rpow_inv_natCast (pow_nonneg (scale_nonneg n) _) hk.ne']
  rfl

/-- Equation (5.29), for the actual admissible intervals in the process. -/
theorem lemma56 (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (cost A b n) (ENNReal.ofReal p) P ∧
    eLpNorm (cost A b n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (factor b ⌈p⌉₊ * (1 + Real.log ((n:ℝ)+2)) ^ 5) := by
  have hk := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have hp' : ENNReal.ofReal p ≤ (⌈p⌉₊:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
  obtain ⟨hm,he⟩ := lemma56_int h hb n hk
  exact ⟨hm.mono_exponent hp',
    (eLpNorm_le_eLpNorm_of_exponent_le hp' hm.aestronglyMeasurable).trans he⟩

#print axioms lemma56
#print axioms removed_le
#print axioms survivor_unique

end
end FirstBatch.IV.Poisson.Collision
