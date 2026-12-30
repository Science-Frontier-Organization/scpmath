import Mathlib.Probability.Variance

/-! # Covariance identities used for the continuous model -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

def cov (P : Measure Ω) (X Y : Ω → ℝ) :=
  (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)

lemma cs_integral (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
  have hm (X : Ω → ℝ) (h : MemLp X 2 P) :
      MemLp (fun ω => ‖X ω‖) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    exact h.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun _ => norm_nonneg _) (ae_of_all P fun _ => norm_nonneg _)
    (hm X hx) (hm Y hy)
  refine abs_integral_le_integral_abs.trans ?_
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at h
  simp only [abs_mul,Real.sqrt_eq_rpow]
  exact h

variable [IsProbabilityMeasure P]

lemma cov_centered (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    cov P X Y = ∫ ω, (X ω - ∫ z, X z ∂P) * (Y ω - ∫ z, Y z ∂P) ∂P := by
  let a := ∫ z, X z ∂P
  let b := ∫ z, Y z ∂P
  have ix := hx.integrable (by norm_num)
  have iy := hy.integrable (by norm_num)
  have it : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  have ix' : Integrable (fun ω => X ω - a) P := ix.sub (integrable_const _)
  have it' : Integrable (fun ω => (X ω - a) * Y ω) P :=
    (hx.sub (memLp_const _)).integrable_mul hy
  change cov P X Y = ∫ ω, (X ω-a) * (Y ω-b) ∂P
  simp_rw [mul_sub]
  rw [integral_sub it' (ix'.mul_const b),integral_mul_const,
    integral_sub ix (integrable_const _),integral_const]
  simp_rw [sub_mul]
  rw [integral_sub it (iy.const_mul a),integral_const_mul]
  simp [cov,a,b,measureReal_def]

theorem cov_bound (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |cov P X Y| ≤ Real.sqrt (variance X P) * Real.sqrt (variance Y P) := by
  rw [cov_centered hx hy,variance_eq_integral hx.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hy.aestronglyMeasurable.aemeasurable]
  exact cs_integral (X := fun ω => X ω - ∫ z, X z ∂P) (Y := fun ω => Y ω - ∫ z, Y z ∂P)
    (hx.sub (memLp_const _)) (hy.sub (memLp_const _))

lemma variance_sum (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    variance (X+Y) P = variance X P + variance Y P + 2 * cov P X Y := by
  have ix := hx.integrable (by norm_num)
  have iy := hy.integrable (by norm_num)
  have it : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  rw [variance_def' (hx.add hy),variance_def' hx,variance_def' hy,cov]
  simp only [Pi.pow_apply,Pi.add_apply]
  have he (ω) : (X ω + Y ω)^2 = X ω^2 + Y ω^2 + 2 * (X ω*Y ω) := by ring
  simp_rw [he]
  have hn : Integrable (fun ω => X ω^2 + Y ω^2) P := hx.integrable_sq.add hy.integrable_sq
  rw [integral_add hn (it.const_mul 2),
    integral_add hx.integrable_sq hy.integrable_sq,integral_const_mul,integral_add ix iy]
  ring

theorem sqrt_variance_sum (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Real.sqrt (variance (X+Y) P) ≤ Real.sqrt (variance X P) + Real.sqrt (variance Y P) := by
  rw [Real.sqrt_le_iff,variance_sum hx hy]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt (variance_nonneg X P), Real.sq_sqrt (variance_nonneg Y P),
    (le_abs_self _).trans (cov_bound hx hy)]

end
end FirstBatch.IV.Poisson
