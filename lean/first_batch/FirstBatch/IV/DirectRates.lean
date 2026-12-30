import FirstBatch.IV.RealStability
import FirstBatch.IV.WindowDyadic

/-! # Slopes from the continuous cut estimates alone -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FirstBatch.IV.Poisson

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud}

lemma Process.direct_mean (h : Process P A volume) :
    ∃ μ : ℝ, Tendsto (fun t => m P A t / t) atTop (𝓝 μ) := by
  have he (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      |m P A (s+t) - m P A s - m P A t| ≤ 129 * Real.sqrt (s+t+1) := by
    obtain ⟨h₁,h₂⟩ := h.mean_superadditive hs ht
    have hu : 1 ≤ Real.sqrt (s+t+1) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ m P A (s+t)-m P A s-m P A t)]
    linarith
  have hn (s : ℝ) : 0 ≤ m P A s := integral_nonneg fun _ => F_nonneg _ _ _
  have hl (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : |m P A t| ≤ m P A 1 := by
    have hh := (h.mean_superadditive ht (sub_nonneg.mpr hu)).1
    rw [show t+(1-t) = 1 by ring] at hh
    rw [abs_of_nonneg (hn t)]
    exact (le_add_of_nonneg_right (hn _)).trans hh
  obtain ⟨μ,hm,_⟩ := real_slope (by norm_num : (0:ℝ) ≤ 129) he hl
  exact ⟨μ,hm⟩

lemma Process.direct_variance (h : Process P A volume) :
    ∃ v : ℝ, Tendsto (fun t => V P A t / t) atTop (𝓝 v) := by
  have hl (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : |V P A t| ≤ 8712 := by
    rw [abs_of_nonneg (show 0 ≤ V P A t from variance_nonneg _ _)]
    linarith [h.global_var ht]
  obtain ⟨v,hv,_⟩ := real_slope (by norm_num : (0:ℝ) ≤ 5200)
    (fun _ _ hs ht => h.equation324 hs ht) hl
  exact ⟨v,hv⟩

/-- The two limiting identities are established by the window recursions,
before any comparison with the limiting rates of the occupied grids. -/
theorem Process.direct_rates (h : Process P A volume) :
    ∃ μ v : ℝ, 0 < μ ∧ 0 ≤ v ∧ Rates P A μ v := by
  obtain ⟨μ,hm⟩ := h.direct_mean
  obtain ⟨v,hv⟩ := h.direct_variance
  have hr : Rates P A μ v := ⟨hm,hv⟩
  have ht : Real.exp (-(1/2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨μ,v,(mul_pos (sub_pos.mpr ht) (Real.log_pos (by norm_num))).trans_le
    (h.lambda_lower hr),?_,hr⟩
  refine ge_of_tendsto hv ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  exact div_nonneg (variance_nonneg _ _) ht'

end
end FirstBatch.IV.Poisson
