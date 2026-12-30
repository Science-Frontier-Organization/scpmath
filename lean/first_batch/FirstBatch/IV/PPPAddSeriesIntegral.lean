import FirstBatch.IV.PPPAddPoint

/-! # Integration over two ordered endpoints increments the series index by two -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Real Set
open scoped Classical ENNReal
noncomputable section

def term (n : ℕ) (x : ℝ) : ℝ := x^n / (n.factorial:ℝ)

lemma term_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ term n x := by
  unfold term
  positivity

lemma term_continuous (n : ℕ) : Continuous (term n) :=
  (continuous_id.pow n).div_const _

lemma term_integral (n : ℕ) (t : ℝ) :
    ∫ x in (0:ℝ)..t, term n x * (t-x) = term (n+2) t := by
  have he (x : ℝ) : term n x * (t-x) = (t*x^n-x^(n+1))/(n.factorial:ℝ) := by
    rw [term,pow_succ]
    ring
  have h₁ : IntervalIntegrable (fun x : ℝ => t*x^n) volume 0 t :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => x^(n+1)) volume 0 t :=
    (continuous_id.pow (n+1)).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,term,
    Nat.factorial_succ,Nat.factorial_succ (n := n),Nat.cast_mul,Nat.cast_mul,
    zero_pow (by omega : n+1 ≠ 0),zero_pow (by omega : n+1+1 ≠ 0)]
  push_cast
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  rw [pow_succ t (n+1)]
  field_simp
  ring

lemma term_slice (n : ℕ) (t x : ℝ) :
    (∫⁻ y : ℝ, (wedge 0 t).indicator (fun z => ENNReal.ofReal (term n z.1)) (x,y)) =
      (Icc 0 t).indicator (fun a => ENNReal.ofReal (term n a * (t-a))) x := by
  have he (y : ℝ) :
      (wedge 0 t).indicator (fun z => ENNReal.ofReal (term n z.1)) (x,y) =
        (Prod.mk x ⁻¹' wedge 0 t).indicator (fun _ => ENNReal.ofReal (term n x)) y := by
    simp [Set.indicator]
  simp_rw [he]
  rw [lintegral_indicator (measurable_prodMk_left (wedge_measurable 0 t)),setLIntegral_const,
    wedge_slice]
  by_cases hx : x ∈ Icc 0 t
  · rw [indicator_of_mem hx,indicator_of_mem hx,ENNReal.ofReal_mul (term_nonneg _ hx.1)]
  · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,mul_zero]

theorem term_wedge (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z in wedge 0 t, ENNReal.ofReal (term n z.1)) = ENNReal.ofReal (term (n+2) t) := by
  have hm : Measurable (fun z : Plane => ENNReal.ofReal (term n z.1)) :=
    ((term_continuous n).measurable.comp measurable_fst).ennreal_ofReal
  have hi : IntervalIntegrable (fun x => term n x * (t-x)) volume 0 t :=
    ((term_continuous n).mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hn : ∀ᵐ x ∂volume.restrict (Ioc 0 t), 0 ≤ term n x * (t-x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (term_nonneg _ hx.1.le) (sub_nonneg.mpr hx.2)
  rw [← lintegral_indicator (wedge_measurable 0 t),Measure.volume_eq_prod,
    lintegral_prod _ (hm.indicator (wedge_measurable 0 t)).aemeasurable]
  simp_rw [term_slice]
  rw [lintegral_indicator measurableSet_Icc,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le ht,
    term_integral]

end
end FirstBatch.IV.Poisson.AddOne.Series
