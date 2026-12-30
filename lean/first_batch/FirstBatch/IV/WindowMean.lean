import FirstBatch.IV.WindowTranslate
import FirstBatch.IV.ContinuousMoments
import FirstBatch.IV.PPPWindow

/-! # The exact mean defect and the unit-window lower bound, equations (3.15)–(3.18) -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s t μ v : ℝ}

theorem Process.integrable_logZ (h : Process P A volume) (hs : 0 ≤ s) (t : ℝ) :
    Integrable (fun ω => logZ A ω s t) P := by
  simpa only [pow_one] using h.logZ_integrable_pow intensity_volume hs t 1

theorem Process.logZ_square (h : Process P A volume) (hs : 0 ≤ s) (t : ℝ) :
    MemLp (fun ω => logZ A ω s t) 2 P :=
  (memLp_two_iff_integrable_sq (h.logZ_measurable_aes s t).aestronglyMeasurable).mpr
    (h.logZ_integrable_pow intensity_volume hs t 2)

theorem Process.equation317 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    m P A (s+t) = m P A s + m P A t + ∫ ω, defect A ω 0 s (s+t) ∂P := by
  have he : (∫ ω, logZ A ω s (s+t) ∂P) = m P A t :=
    (h.logZ_shift h hs ht).integral_eq
  have hi := h.integrable_logZ le_rfl (s+t)
  have hj := h.integrable_logZ le_rfl s
  have hk : Integrable (fun ω => logZ A ω 0 (s+t) - logZ A ω 0 s) P := hi.sub hj
  unfold defect
  rw [integral_sub hk (h.integrable_logZ hs _),integral_sub hi hj,he]
  unfold m F
  ring

theorem Process.equation315 (h : Process P A volume) (ht : 0 ≤ t) :
    m P A (2*t) = 2*m P A t + ∫ ω, defect A ω 0 t (2*t) ∂P := by
  rw [two_mul,two_mul,h.equation317 ht ht]

theorem Process.mean_superadditive (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    m P A s + m P A t ≤ m P A (s+t) ∧ m P A (s+t) ≤ m P A s + m P A t + 129 := by
  rw [h.equation317 hs ht]
  exact ⟨le_add_of_nonneg_right (integral_nonneg_of_ae
    (h.defect_nonneg hs (le_add_of_nonneg_right ht))),
    add_le_add le_rfl (h.defect_mean_le intensity_volume hs (le_add_of_nonneg_right ht))⟩

lemma unit_log_lower {S : Cloud} (h : ¬ avoids S (wedge 0 1)) :
    Real.log 2 ≤ logPacks pairwiseFit (windowPoints 0 1 S) := by
  unfold avoids at h
  push_neg at h
  obtain ⟨y,hy,he⟩ := h
  have hm : y ∈ windowPoints 0 1 S := mem_filter.mpr ⟨hy,he⟩
  have h₂ : countPacks pairwiseFit {y} = 2 := by
    rw [countPacks_pairwise (by simp)]
    simp
  have ht := countPacks_mono pairwiseFit (singleton_subset_iff.mpr hm)
  rw [h₂] at ht
  exact Real.log_le_log (by norm_num) (by exact_mod_cast ht)

theorem Process.unit_mean_lower (h : Process P A volume) :
    (1 - Real.exp (-(1/2))) * Real.log 2 ≤ m P A 1 := by
  let E := {ω | avoids (A 2 ω) (wedge 0 1)}
  have hs : wedge 0 1 ⊆ triangle 2 := wedge_subset le_rfl (by norm_num)
  have hm : MeasurableSet E := h.measurable _ _ (wedge_measurable _ _) hs
  have he : P.real E = Real.exp (-(1/2)) := by
    rw [Measure.real,h.void _ _ (wedge_measurable _ _) hs,wedge_area zero_le_one,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hi : Integrable (Eᶜ.indicator (fun _ => Real.log 2)) P :=
    (integrable_const _).indicator hm.compl
  have hu : ∀ᵐ ω ∂P, Eᶜ.indicator (fun _ => Real.log 2) ω ≤ F A ω 1 := by
    filter_upwards [h.consistent] with ω hω
    by_cases hg : ω ∈ E
    · rw [Set.indicator_of_not_mem (show ω ∉ Eᶜ from fun h' => h' hg)]
      exact F_nonneg _ _ _
    · rw [Set.indicator_of_mem hg,F,logZ_window hω (by norm_num : (1:ℝ) < (2:ℕ)) 0]
      exact unit_log_lower hg
  have hl := integral_mono_ae hi (h.integrable_logZ le_rfl _) hu
  rw [integral_indicator_const _ hm.compl,smul_eq_mul,measureReal_compl hm,he,
    measureReal_def,measure_univ,ENNReal.toReal_one] at hl
  exact hl

theorem Process.equation318 (h : Process P A volume) (n : ℕ) :
    (n:ℝ) * (1 - Real.exp (-(1/2))) * Real.log 2 ≤ m P A n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact integral_nonneg fun ω => F_nonneg _ _ _
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [(h.mean_superadditive (Nat.cast_nonneg n) zero_le_one).1,h.unit_mean_lower]

theorem Process.lambda_lower (h : Process P A volume) (hr : Rates P A μ v) :
    (1 - Real.exp (-(1/2))) * Real.log 2 ≤ μ := by
  refine ge_of_tendsto (hr.1.comp (tendsto_natCast_atTop_atTop (R := ℝ))) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  exact le_trans (le_of_eq (by ring)) (h.equation318 n)

omit [IsProbabilityMeasure P] in
theorem Rates.equation316 (hr : Rates P A μ v) (ht : 0 < t) :
    Tendsto (fun j : ℕ => m P A (2^j*t) / 2^j) atTop (𝓝 (μ*t)) ∧
    Tendsto (fun j : ℕ => V P A (2^j*t) / 2^j) atTop (𝓝 (v*t)) := by
  have hx : Tendsto (fun j : ℕ => (2:ℝ)^j*t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const ht
  constructor
  · apply ((hr.1.comp hx).mul_const t).congr
    intro j
    simp only [Function.comp_apply]
    field_simp
    ring
  · apply ((hr.2.comp hx).mul_const t).congr
    intro j
    simp only [Function.comp_apply]
    field_simp
    ring

end
end FirstBatch.IV.Poisson
