import FirstBatch.IV.CLTRosenthalBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # IV Appendix A.2. Conditional cancellation and one-step estimates -/

namespace FirstBatch.IV.Rosenthal
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {H : ι → Ω → ℝ} {m k j : ℕ}

def moment (P : Measure Ω) (m : ℕ) (X : Ω → ℝ) := ∫ ω, |X ω|^m ∂P

omit [IsProbabilityMeasure P] in
lemma moment_nonneg (P : Measure Ω) (m : ℕ) (X : Ω → ℝ) : 0 ≤ moment P m X :=
  integral_nonneg fun _ => by positivity

omit [IsProbabilityMeasure P] in
lemma signed_memLp (hx : Measurable X) (hk : 0 < k)
    (hi : Integrable (fun ω => |X ω|^k) P) : MemLp X (k:ℝ≥0∞) P := by
  rw [← integrable_norm_rpow_iff hx.aestronglyMeasurable (by positivity) (by finiteness)]
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs] using hi

lemma power_integrable (hx : MemLp X (k:ℝ≥0∞) P) (hj : j ≤ k) :
    Integrable (fun ω => |X ω|^j) P := by
  by_cases hz : j=0
  · simp [hz]
  have hm : MemLp X (j:ℝ≥0∞) P := hx.mono_exponent (by exact_mod_cast hj)
  simpa only [Real.norm_eq_abs] using hm.integrable_norm_pow hz

lemma square_integrable (hx : MemLp X (k:ℝ≥0∞) P) (hk : 2 ≤ k) :
    Integrable (fun ω => X ω ^ 2) P := by
  simpa only [sq_abs] using power_integrable hx hk

lemma slope_integrable (hx : MemLp X ((m+2:ℕ):ℝ≥0∞) P) :
    Integrable (fun ω => slope m (X ω)) P := by
  have i := (power_integrable hx (Nat.le_succ (m+1))).const_mul ((m:ℝ)+2)
  have hm : Measurable (slope m) := by unfold slope; fun_prop
  exact i.mono' (hm.comp_aemeasurable hx.1.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω => by rw [Real.norm_eq_abs,slope_abs])

lemma increment (hX : MemLp X ((m+2:ℕ):ℝ≥0∞) P)
    (hY : MemLp Y ((m+2:ℕ):ℝ≥0∞) P)
    (h : IndepFun X Y P) (hz : ∫ ω, Y ω ∂P = 0) :
    moment P (m+2) (fun ω => X ω + Y ω) ≤ moment P (m+2) X +
      stepConst m * (moment P m X * (∫ ω, Y ω^2 ∂P) + moment P (m+2) Y) := by
  have i₀ := power_integrable (hX.add hY) le_rfl
  have i₁ := power_integrable hX le_rfl
  have i₂ := power_integrable hY le_rfl
  have is := slope_integrable hX
  have iy := hY.integrable (by exact_mod_cast (show 1 ≤ m+2 by omega))
  have ix := power_integrable hX (show m ≤ m+2 by omega)
  have iq := square_integrable hY (by omega)
  have a : IndepFun (fun ω => slope m (X ω)) Y P :=
    h.comp (show Measurable (slope m) by unfold slope; fun_prop) measurable_id
  have b : IndepFun (fun ω => |X ω|^m) (fun ω => Y ω ^ 2) P :=
    h.comp (show Measurable (fun x : ℝ => |x|^m) by fun_prop)
      (show Measurable (fun y : ℝ => y^2) by fun_prop)
  have i₃ : Integrable (fun ω => slope m (X ω)*Y ω) P := a.integrable_mul is iy
  have i₄ : Integrable (fun ω => |X ω|^m * Y ω^2) P := b.integrable_mul ix iq
  refine (integral_mono i₀ ((i₁.add i₃).add ((i₄.add i₂).const_mul (stepConst m)))
    (fun ω => step m (X ω) (Y ω))).trans_eq ?_
  erw [integral_add (i₁.add i₃) ((i₄.add i₂).const_mul (stepConst m)),
    integral_add i₁ i₃,integral_const_mul,integral_add i₄ i₂,
    a.integral_mul' is.1 iy.1,b.integral_mul' ix.1 iq.1,hz,mul_zero,add_zero]
  rfl

lemma absorption {V : ℝ} (hv : 0 ≤ V) (hX : MemLp X ((m+2:ℕ):ℝ≥0∞) P) :
    V * moment P m X ≤ moment P (m+2) X + V^(((m+2:ℕ):ℝ)/2) := by
  have i₁ := power_integrable hX (show m ≤ m+2 by omega)
  have i₂ := power_integrable hX le_rfl
  have h := integral_mono (i₁.const_mul V) (i₂.add (integrable_const (V^(((m+2:ℕ):ℝ)/2))))
    (fun ω => absorb m hv (X ω))
  simpa [moment,integral_const_mul,integral_add i₂ (integrable_const _)] using h

end
end FirstBatch.IV.Rosenthal
