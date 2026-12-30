import FirstBatch.IV.PPPAddSeriesMeas
import FirstBatch.IV.PPPAddSeriesIntegral
import FirstBatch.IV.AnnealedLimit

/-! # Equation (3.39) term by term, for the actual k-element pack counts -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

/-- Even before taking expectations the sizes partition all packs. -/
theorem coeff_series (t : ℝ) (C : Cloud) :
    HasSum (fun k => (coeff k t C:ℝ)) (number 0 t C:ℝ) := by
  let U := packs pairwiseFit (windowPoints 0 t C)
  let K := U.image Finset.card
  have h₁ : ∀ k ∉ K, (coeff k t C:ℝ) = 0 := by
    intro k hk
    have he : family k t C = ∅ := filter_eq_empty_iff.mpr fun S hS he =>
      hk (mem_image.mpr ⟨S,hS,he⟩)
    simp [coeff,he]
  have hs := hasSum_sum_of_ne_finset_zero h₁
  have he : U.card = ∑ k ∈ K, coeff k t C :=
    card_eq_sum_card_fiberwise (f := Finset.card) (fun S hS => mem_image_of_mem _ hS)
  rw [← Nat.cast_sum,← he] at hs
  exact hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Cloud} {A : ℕ → Ω → Cloud} {N : ℕ} {t : ℝ}

theorem coeff_lintegral (h : Window P X volume (triangle N))
    (k : ℕ) (ht : 0 ≤ t) (hN : t < N) :
    (∫⁻ ω, (coeff k t (X ω):ℝ≥0∞) ∂P) = ENNReal.ofReal (term (2*k) t) := by
  induction k generalizing t with
  | zero => simp [coeff_zero,term]
  | succ k ih =>
    rw [expectation_step h k hN,show 2*(k+1) = 2*k+2 by omega,← term_wedge _ ht]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (wedge_measurable _ _)] with z hz
    exact ih hz.1 (hz.2.1.trans_le hz.2.2 |>.trans hN)

theorem coeff_expected (h : Window P X volume (triangle N))
    (k : ℕ) (ht : 0 ≤ t) (hN : t < N) :
    Integrable (fun ω => (coeff k t (X ω):ℝ)) P ∧
    (∫ ω, (coeff k t (X ω):ℝ) ∂P) = t^(2*k) / ((2*k).factorial:ℝ) := by
  have mh : Measurable (fun ω => (coeff k t (X ω):ℝ)) := by
    simpa only [ENNReal.toReal_natCast] using
      (coeff_measurable k h.map_measurable (measurable_const (a := t)) (fun _ => hN)).ennreal_toReal
  have hp : 0 ≤ᵐ[P] fun ω => (coeff k t (X ω):ℝ) := ae_of_all _ fun _ => Nat.cast_nonneg _
  have he := coeff_lintegral h k ht hN
  refine ⟨⟨mh.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩,?_⟩
  · simp_rw [ENNReal.ofReal_natCast,he]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hp mh.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast,he,ENNReal.toReal_ofReal (term_nonneg _ ht)]
    rfl

/-- The j-th summand of (3.39) is the expected number of j-element packs.
The identity holds even at t=0. -/
theorem eq339_terms (h : Process P A volume) (ht : 0 ≤ t) :
    (∀ ω, HasSum (fun k => (coeff k t (A (level t) ω):ℝ)) (Z A ω 0 t:ℝ)) ∧
    (∀ k, Integrable (fun ω => (coeff k t (A (level t) ω):ℝ)) P ∧
      (∫ ω, (coeff k t (A (level t) ω):ℝ) ∂P) = t^(2*k) / ((2*k).factorial:ℝ)) ∧
    HasSum (fun k => ∫ ω, (coeff k t (A (level t) ω):ℝ) ∂P)
      (∫ ω, (Z A ω 0 t:ℝ) ∂P) ∧ (∫ ω, (Z A ω 0 t:ℝ) ∂P) = Real.cosh t := by
  have hc := fun k => coeff_expected (planar h intensity_volume _) k ht (level_lt t)
  obtain ⟨_,_,hcosh⟩ := h.equation339 ht
  refine ⟨fun _ => coeff_series _ _,hc,?_,hcosh⟩
  simp_rw [fun k => (hc k).2]
  rw [hcosh]
  exact Real.hasSum_cosh t

end
end FirstBatch.IV.Poisson.AddOne.Series
