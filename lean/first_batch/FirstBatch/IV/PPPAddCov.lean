import FirstBatch.IV.PPPAddJensen
import FirstBatch.IV.PPPDiscrepancyShift
import FirstBatch.IV.ContinuousCov
import FirstBatch.IV.RealWindow

/-! # The variance lower bound by counting points on the short strip -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Finset E}
    {ν : Measure E} {W D : Set E}

omit [IsProbabilityMeasure P] in
lemma Window.count_L₂ (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W) :
    MemLp (count X D) 2 P := by
  apply (memLp_two_iff_integrable_sq (h.count_measurable mD hD).aestronglyMeasurable).mpr
  have mf := (h.measurable mD hD).aemeasurable (μ := P)
  have mg := measurable_of_countable (fun n : ℕ => (n:ℝ)^2)
  apply (integrable_map_measure mg.aestronglyMeasurable mf).mp
  rw [h.poisson mD hD]
  exact (PPP.poisson_power _ 2).1

theorem Window.count_variance (h : Window P X ν W) (mD : MeasurableSet D)
    (hD : D ⊆ W) : variance (count X D) P = ν.real D := by
  have mf := (h.measurable mD hD).aemeasurable (μ := P)
  have mg := measurable_of_countable (fun n : ℕ => (n:ℝ)*((n:ℝ)-1))
  have hm : (∫ ω, count X D ω * (count X D ω - 1) ∂P) = (ν.real D)^2 := by
    unfold count
    rw [← integral_map mf mg.aestronglyMeasurable,h.poisson mD hD]
    simpa [Measure.real] using (PPP.poisson_shift_two (ν D).toNNReal
      (f := fun _ => 1) (fun _ => zero_le_one) (integrable_const _)).2
  have hp := h.count_L₂ mD hD
  have he : ∫ ω, count X D ω ∂P = ν.real D := (h.first_moment mD hD).2
  simp_rw [mul_sub,mul_one,← sq] at hm
  rw [integral_sub hp.integrable_sq (hp.integrable (by norm_num)),he] at hm
  rw [variance_def' hp,he]
  simp only [Pi.pow_apply]
  linarith

variable {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {T : ℝ}

def M (A : ℕ → Ω → Cloud) (T : ℝ) := count (A (level T)) (strip T)

omit [MeasurableSpace Ω] in
lemma M_nonneg (A : ℕ → Ω → Cloud) (T : ℝ) (ω : Ω) : 0 ≤ M A T ω := count_nonneg _ _ _

lemma M_measurable (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) : Measurable (M A T) :=
  (planar h hr _).count_measurable (strip_measurable _) (strip_subset _)

lemma M_L₂ (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) : MemLp (M A T) 2 P :=
  (planar h hr _).count_L₂ (strip_measurable _) (strip_subset _)

lemma M_mean (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) :
    ∫ ω, M A T ω ∂P = ρ.real (strip T) :=
  ((planar h hr _).first_moment (strip_measurable _) (strip_subset _)).2

theorem M_variance (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) :
    variance (M A T) P = ρ.real (strip T) :=
  (planar h hr _).count_variance (strip_measurable _) (strip_subset _)

lemma F_L₂ (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) : MemLp (fun ω => F A ω T) 2 P := by
  simpa only [ENNReal.ofReal_ofNat] using
    h.logZ_memLp hr (le_refl (0:ℝ)) T (show (0:ℝ) < 2 by norm_num)

theorem gain_cov (h : Process P A ρ) (hr : Intensity ρ) (T : ℝ) :
    Integrable (fun z => ∫ ω, gain T z (A (level T) ω) ∂P) (ρ.restrict (strip T)) ∧
    cov P (M A T) (fun ω => F A ω T) = ∫ z in strip T, ∫ ω, gain T z (A (level T) ω) ∂P ∂ρ := by
  have hm : MemLp (count (A (level T)) (strip T)) 2 P := M_L₂ h hr T
  have hf : MemLp (fun ω => H 0 T (A (level T) ω)) 2 P := F_L₂ h hr T
  have he := (planar h hr (level T)).covariance (strip_measurable T) (strip_subset T)
    (H_measurable (le_refl (0:ℝ)) (level_lt T)) (hf.integrable (by norm_num))
    (hm.integrable_mul hf)
  let J := fun (d : DecidableEq Plane) (z : Plane) => ∫ ω,
    H 0 T (@insert Plane Cloud (@Finset.instInsert Plane d) z (A (level T) ω)) -
      H 0 T (A (level T) ω) ∂P
  let d := (inferInstance : DecidableEq Plane)
  change Integrable (J d) (ρ.restrict (strip T)) ∧
    cov P (M A T) (fun ω => F A ω T) = ∫ z in strip T, J d z ∂ρ
  rw [Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))]
  unfold cov M
  exact he

theorem gain_cov_le (h : Process P A ρ) (hr : Intensity ρ) {d : ℝ}
    (hh : ∀ z ∈ strip T, d ≤ ∫ ω, gain T z (A (level T) ω) ∂P) :
    d * ρ.real (strip T) ≤ cov P (M A T) (fun ω => F A ω T) := by
  haveI := (planar h hr _).restrict_finite (strip_subset T)
  obtain ⟨hi,he⟩ := gain_cov h hr T
  rw [he]
  have ht : ∀ᵐ z ∂(ρ.restrict (strip T)), d ≤ ∫ ω, gain T z (A (level T) ω) ∂P :=
    (ae_restrict_mem (strip_measurable T)).mono hh
  refine le_trans ?_ (integral_mono_ae (integrable_const d) hi ht)
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem eq337 (h : Process P A volume) (T : ℝ) :
    cov P (fun ω => F A ω T) (M A T) = ∫ z in strip T, ∫ ω, gain T z (A (level T) ω) ∂P ∧
    d₀ * volume.real (strip T) ≤ cov P (fun ω => F A ω T) (M A T) := by
  have he : cov P (fun ω => F A ω T) (M A T) = cov P (M A T) (fun ω => F A ω T) := by
    unfold cov
    simp_rw [mul_comm (F A _ T)]
    rw [mul_comm (∫ ω, F A ω T ∂P)]
  rw [he]
  exact ⟨(gain_cov h intensity_volume T).2,gain_cov_le h intensity_volume
    (fun _ hz => eq335 h hz)⟩

theorem eq338 (h : Process P A volume) (T : ℝ) :
    d₀ * volume.real (strip T) ≤ Real.sqrt (V P A T * volume.real (strip T)) := by
  have ha := ((eq337 h T).2.trans (le_abs_self _)).trans
    (cov_bound (F_L₂ h intensity_volume T) (M_L₂ h intensity_volume T))
  rw [M_variance h intensity_volume,← Real.sqrt_mul (variance_nonneg _ _)] at ha
  exact ha

theorem variance_lower (h : Process P A volume) (hT : 1 ≤ T) :
    d₀ ^ 2 * (T-1/2) ≤ V P A T := by
  have ha := eq338 h T
  rw [strip_area_real hT] at ha
  have ht : 0 < T-1/2 := by linarith
  have hd := d₀_pos
  have hv : 0 ≤ V P A T := variance_nonneg _ _
  have hsq := pow_le_pow_left₀ (by positivity) ha 2
  rw [Real.sq_sqrt (by positivity),mul_pow] at hsq
  rw [sq (T-1/2),← mul_assoc] at hsq
  exact le_of_mul_le_mul_right hsq ht

end
end FirstBatch.IV.Poisson.AddOne
