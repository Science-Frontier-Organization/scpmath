import FirstBatch.IV.AllPrefixes
import FirstBatch.IV.JointLimit

/-! # The coupling error on the fluctuation scale, equation (6.8) -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section
open ClockGrid Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} {A : ℕ → Ω → Cloud}
   {P : Measure Ω} {T : ℕ → Measure (Sample b × Ω)}

namespace UniformCouplings

theorem equation68_lp (h : UniformCouplings b P A T) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => eLpNorm (fun w => discrepancy b n A w / fourthRoot n)
      (ENNReal.ofReal p) (T n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hx⟩ := h.2 p hp
  have ht := (ell_small 5).const_mul C
  rw [mul_zero] at ht
  have hu := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hv := fourthRoot_pos (show (0:ℝ) < n by positivity)
  have he : (fun w => discrepancy b n A w / fourthRoot n) =
      (fourthRoot n)⁻¹ • discrepancy b n A := by
    ext
    simp [div_eq_inv_mul]
  rw [he,eLpNorm_const_smul,Real.enorm_eq_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hx n).2 bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold ell
  exact le_of_eq (by ring)

def except (b n : ℕ) (A : ℕ → Ω → Cloud) :=
  {w | ell n ^ 6 ≤ discrepancy b n A w}

theorem except_limit (h : UniformCouplings b P A T) :
    Tendsto (fun n => T n (except b n A)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hx⟩ := h.2 1 le_rfl
  rw [ENNReal.ofReal_one] at hx
  have ht : Tendsto (fun n => C / ell n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ell_tendsto
  have hu := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) ?_
  intro n
  have he := ell_pos n
  have hf : ENNReal.ofReal (ell n^6) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hh := meas_ge_le_lintegral_div (hx n).1.aestronglyMeasurable.enorm hf ENNReal.ofReal_ne_top
  rw [← eLpNorm_one_eq_lintegral_enorm] at hh
  refine le_trans (measure_mono ?_) (hh.trans
    ((ENNReal.div_le_div_right (hx n).2 _).trans ?_))
  · intro w hw
    simp only [Set.mem_setOf_eq,Real.enorm_eq_ofReal (discrepancy_nonneg b n A w)]
    exact ENNReal.ofReal_le_ofReal hw
  · rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change C * ell n^5 / ell n^6 ≤ C/ell n
    apply le_of_eq
    field_simp
    ring

theorem equation68 (h : UniformCouplings b P A T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => T n {w | ε ≤ discrepancy b n A w / fourthRoot n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.except_limit
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(ell_small 6).eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hε' hn
  have hv := fourthRoot_pos (show (0:ℝ) < n by positivity)
  apply measure_mono
  intro w hw
  exact le_of_lt ((div_lt_div_iff_of_pos_right hv).mp (lt_of_lt_of_le hε' hw))

end UniformCouplings

end
end FirstBatch.IV
