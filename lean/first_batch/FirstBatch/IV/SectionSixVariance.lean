import FirstBatch.IV.WindowVariance
import FirstBatch.IV.LinkedMoment

/-!
# IV §6.4. Variances on a coupling

The estimates retain the actual centered L² norm on the coupling space.
Both marginal variances are identified by measure preservation.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Comparison
variable {X Y : Ω → ℝ}

/-- The ordinary finite real L² norm for the square-integrable variables below. -/
def norm₂ (P : Measure Ω) (X : Ω → ℝ) := (eLpNorm X 2 P).toReal

omit [IsProbabilityMeasure P] in
lemma norm₂_nonneg (P : Measure Ω) (X : Ω → ℝ) : 0 ≤ norm₂ P X := ENNReal.toReal_nonneg

lemma center_mem (hx : MemLp X 2 P) : MemLp (centered P X) 2 P :=
  hx.sub (memLp_const _)

lemma norm₂_centered (hx : MemLp X 2 P) :
    norm₂ P (centered P X) = Real.sqrt (variance X P) := by
  rw [norm₂,(center_mem hx).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    variance_eq_integral hx.aestronglyMeasurable.aemeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [ENNReal.toReal_ofReal (by positivity),Real.sqrt_eq_rpow,one_div]
  rfl

lemma centered_sub (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    centered P X = centered P Y + centered P (X-Y) := by
  funext ω
  unfold centered
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_sub (hx.integrable (by norm_num)) (hy.integrable (by norm_num))]
  ring

lemma shift (hx : MemLp X 2 P) (a : ℝ) :
    variance (fun ω => X ω - a) P = variance X P := by
  have hi := hx.integrable (by norm_num)
  rw [variance_eq_integral (hx.aestronglyMeasurable.aemeasurable.sub_const _),
    variance_eq_integral hx.aestronglyMeasurable.aemeasurable,
    integral_sub hi (integrable_const a),integral_const,measureReal_univ_eq_one,one_smul]
  simp only [sub_sub_sub_cancel_right]

lemma identity (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    variance X P - variance Y P =
      variance (centered P (X-Y)) P + 2 * cov P Y (centered P (X-Y)) := by
  have hs := variance_sum hy (center_mem (hx.sub hy))
  have he : Y + centered P (X-Y) = fun ω => X ω - (∫ z, (X-Y) z ∂P) := by
    funext ω
    simp only [Pi.add_apply,centered,Pi.sub_apply]
    ring
  rw [he,shift hx] at hs
  linarith

lemma gap (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |variance X P - variance Y P| ≤
      norm₂ P (centered P (X-Y)) ^ 2 +
        2 * Real.sqrt (variance Y P) * norm₂ P (centered P (X-Y)) := by
  rw [identity hx hy]
  refine (abs_add_le _ _).trans ?_
  have hc : variance (centered P (X-Y)) P = variance (X-Y) P := shift (hx.sub hy) _
  have hd := cov_bound hy (center_mem (hx.sub hy))
  rw [hc] at hd
  rw [hc,abs_of_nonneg (variance_nonneg _ _),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    norm₂_centered (hx.sub hy),Real.sq_sqrt (variance_nonneg _ _),mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num))

lemma transport {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {f : Γ → Ω} (hf : MeasurePreserving f Q P) (hx : MemLp X 2 P) :
    MemLp (fun z => X (f z)) 2 Q ∧ variance (fun z => X (f z)) Q = variance X P := by
  obtain ⟨hi,he⟩ := lift_integral hf (hx.integrable (by norm_num))
  obtain ⟨hi₂,he₂⟩ := lift_integral hf hx.integrable_sq
  have hu := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hi₂
  refine ⟨hu,?_⟩
  rw [variance_def' hu,variance_def' hx,he]
  simp only [Pi.pow_apply]
  rw [he₂]

end Comparison
end
end FirstBatch.IV
