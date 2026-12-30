import FirstBatch.IV.PPPCutGrid

/-! # IV §3.2. A uniform exponential moment in the continuous model

Fatou's lemma needs only the pointwise eventual agreement of the three
windows and the finite mesh bound. No separate domination assumption on
the limiting point process is required. -/

namespace FirstBatch.IV.Poisson.Process
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t : ℝ}

theorem exp_defect_lintegral (h : Process P A ρ) (hr : Intensity ρ) (hs : s ≤ u) (ht : u ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (defect A ω s u t)) ∂P) ≤ ENNReal.ofReal 129 := by
  let f := fun n ω => ENNReal.ofReal (Real.exp (Cut.atMesh A s u t n ω))
  have hf (n) : Measurable (f n) := (Cut.atMesh_measurable h s u t n).exp.ennreal_ofReal
  have hu (n) : (∫⁻ ω, f n ω ∂P) ≤ ENNReal.ofReal 129 := by
    have hm := Cut.mesh_exp h hr s u t n
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal hm.2
  have he : (∫⁻ ω, ENNReal.ofReal (Real.exp (defect A ω s u t)) ∂P) =
      ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [Cut.eventual h hs ht] with ω hω
    have hc : Tendsto (fun n => f n ω) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (defect A ω s u t)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp [f,hn]
    exact hc.liminf_eq.symm
  rw [he]
  refine (lintegral_liminf_le hf).trans (liminf_le_of_le (h := ?_))
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans (hu n)

theorem integrable_exp_defect (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) : Integrable (fun ω => Real.exp (defect A ω s u t)) P := by
  refine ⟨(h.defect_measurable hs ht).exp.aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr
    ((h.exp_defect_lintegral hr hs ht).trans_lt ENNReal.ofReal_lt_top)

theorem exp_defect (h : Process P A ρ) (hr : Intensity ρ) (hs : s ≤ u) (ht : u ≤ t) :
    (∫ ω, Real.exp (defect A ω s u t) ∂P) ≤ 129 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 129),
    ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_defect hr hs ht)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact h.exp_defect_lintegral hr hs ht

theorem integrable_defect_pow (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) (a : ℕ) : Integrable (fun ω => defect A ω s u t ^ a) P := by
  refine ((h.integrable_exp_defect hr hs ht).const_mul ((a:ℝ)^a)).mono'
    ((h.defect_measurable hs ht).pow_const a).aestronglyMeasurable ?_
  filter_upwards [h.defect_nonneg hs ht] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hω a)]
  exact Grid.pow_le_exp hω a

theorem defect_moment (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) (a : ℕ) :
    (∫ ω, defect A ω s u t ^ a ∂P) ≤ (a:ℝ)^a * 129 := by
  refine (integral_mono_ae (h.integrable_defect_pow hr hs ht a)
    ((h.integrable_exp_defect hr hs ht).const_mul ((a:ℝ)^a)) ?_).trans ?_
  · filter_upwards [h.defect_nonneg hs ht] with ω hω
    exact Grid.pow_le_exp hω a
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.exp_defect hr hs ht) (by positivity)

theorem integrable_defect (h : Process P A ρ) (hr : Intensity ρ) (hs : s ≤ u) (ht : u ≤ t) :
    Integrable (fun ω => defect A ω s u t) P := by
  simpa using h.integrable_defect_pow hr hs ht 1

theorem defect_mean_le (h : Process P A ρ) (hr : Intensity ρ) (hs : s ≤ u) (ht : u ≤ t) :
    (∫ ω, defect A ω s u t ∂P) ≤ 129 := by
  simpa using h.defect_moment hr hs ht 1

end
end FirstBatch.IV.Poisson.Process
