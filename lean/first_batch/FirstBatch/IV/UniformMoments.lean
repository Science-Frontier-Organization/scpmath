import FirstBatch.IV.DiscreteStats
import FirstBatch.IV.Moments
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Real moment bounds and uniform integrability, Appendix A.7 -/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace FirstBatch.IV

noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ}

/-- An explicit L² criterion in mathlib's probability-space convention. -/
theorem uniformIntegrable_of_square (hx : ∀ i, AEMeasurable (X i) P)
    {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ i, Integrable (fun ω => X i ω ^ 2) P)
    (hh : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ C) :
    UniformIntegrable X 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun i => (hx i).aestronglyMeasurable) ?_
  intro ε hε
  let K := (C+1)/ε
  have hk : 0 < K := by unfold K; positivity
  have hc : C/K ≤ ε := by
    rw [div_le_iff₀ hk]
    dsimp [K]
    rw [mul_div_cancel₀ _ hε.ne']
    linarith
  refine ⟨⟨K,hk.le⟩,fun i => ?_⟩
  have hg := (hi i).div_const K
  have hn : 0 ≤ᵐ[P] fun ω => X i ω ^ 2 / K := ae_of_all _ fun _ => by
    change (0:ℝ) ≤ _ ^ 2 / K
    positivity
  have hd : (∫ ω, X i ω ^ 2 / K ∂P) ≤ ε := by
    rw [integral_div]
    exact (div_le_div_of_nonneg_right (hh i) hk.le).trans hc
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hd)
  rw [ofReal_integral_eq_lintegral_ofReal hg hn]
  refine lintegral_mono fun ω => ?_
  rw [← ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  by_cases hk' : ω ∈ {x | (⟨K,hk.le⟩:ℝ≥0) ≤ ‖X i x‖₊}
  · rw [Set.indicator_of_mem hk',le_div_iff₀ hk]
    have ht : K ≤ ‖X i ω‖ := hk'
    refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
    rw [Real.norm_eq_abs,← sq,sq_abs]
  · rw [Set.indicator_of_not_mem hk',norm_zero]
    positivity

/-- Uniform bounds for every natural absolute moment, for all indices. -/
def UniformMoments (P : Measure Ω) (X : ι → Ω → ℝ) :=
  (∀ i, Measurable (X i)) ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun ω => |X i ω|^k) P ∧
    (∫ ω, |X i ω|^k ∂P) ≤ C

theorem UniformMoments.real_bound (h : UniformMoments P X) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun ω => |X i ω|^p) P ∧
      (∫ ω, |X i ω|^p ∂P) ≤ C := by
  obtain ⟨C,hC,hx⟩ := h.2 ⌈p⌉₊
  have he (x : ℝ) : |x|^p ≤ 1 + |x|^⌈p⌉₊ := by
    rcases le_total |x| 1 with hl|hl
    · exact (Real.rpow_le_one (abs_nonneg _) hl hp).trans (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le zero_le_one
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _)
  refine ⟨1+C,by positivity,fun i => ?_⟩
  obtain ⟨hi,hb⟩ := hx i
  have hv := (integrable_const (μ := P) (1:ℝ)).add hi
  have hf : Integrable (fun ω => |X i ω|^p) P := by
    apply hv.mono' (((h.1 i).abs.pow_const p).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact he _
  refine ⟨hf,(integral_mono hf hv (fun ω => he _)).trans ?_⟩
  rw [integral_add' (integrable_const _) hi,integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add_left hb _

theorem UniformMoments.real_ui (h : UniformMoments P X) {p : ℝ} (hp : 0 ≤ p) :
    UniformIntegrable (fun i ω => |X i ω| ^ p) 1 P := by
  obtain ⟨C,hC,hx⟩ := h.real_bound (show 0 ≤ p*(2:ℕ) by positivity)
  simp_rw [Real.rpow_mul_natCast (abs_nonneg _)] at hx
  exact uniformIntegrable_of_square
    (fun i => ((h.1 i).abs.pow_const p).aemeasurable) hC (fun i => (hx i).1) (fun i => (hx i).2)

theorem UniformMoments.signed_ui (h : UniformMoments P X) (p : ℕ) :
    UniformIntegrable (fun i ω => X i ω ^ p) 1 P := by
  obtain ⟨C,hC,hx⟩ := h.2 (p*2)
  have he (x : ℝ) : |x|^(p*2) = (x^p)^2 := by
    rw [pow_mul,← abs_pow x p,sq_abs]
  simp_rw [he] at hx
  exact uniformIntegrable_of_square
    (fun i => ((h.1 i).pow_const p).aemeasurable) hC (fun i => (hx i).1) (fun i => (hx i).2)

end
end FirstBatch.IV
