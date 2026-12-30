import FirstBatch.V.Exchange

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ} {i j n : ℕ}

def variance (Z : α → ℝ) (μ : Measure α) := ∫ x, (Z x - ∫ y, Z y ∂μ) ^ 2 ∂μ

theorem bias_variance (hz : MemLp Z 2 μ) (a : ℝ) :
    ∫ x, (Z x - a)^2 ∂μ = (∫ x, Z x ^ 2 ∂μ) - 2*a*(∫ x, Z x ∂μ) + a^2 := by
  have zi := hz.integrable one_le_two
  have e : (fun x => (Z x - a)^2) = fun x => Z x ^ 2 - 2*a*Z x + a^2 := by
    funext x
    ring
  erw [e,integral_add (hz.integrable_sq.sub (zi.const_mul (2*a))) (integrable_const _),
    integral_sub hz.integrable_sq (zi.const_mul _),integral_const_mul, integral_const]
  simp

theorem var_eq (hz : MemLp Z 2 μ) :
    variance Z μ = (∫ x, Z x ^ 2 ∂μ) - (∫ x, Z x ∂μ)^2 := by
  rw [variance,bias_variance μ hz]
  ring

omit [IsProbabilityMeasure μ] in
theorem var_nonneg (Z : α → ℝ) : 0 ≤ variance Z μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem indep_second (mz : Measurable Z) :
    ∫ w, Z (w 0) * Z (w 1) ∂iid μ = (∫ x, Z x ∂μ)^2 := by
  have idp : IndepFun (fun w : ℕ → α => Z (w 0)) (fun w => Z (w 1)) (iid μ) :=
    ((indep μ).indepFun (by decide : (0:ℕ) ≠ 1)).comp mz mz
  rw [idp.integral_mul' (mz.comp (measurable_pi_apply _)).aestronglyMeasurable
        (mz.comp (measurable_pi_apply _)).aestronglyMeasurable,
      coord_mean μ mz,coord_mean μ mz,pow_two]

theorem mean_diff (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    ∫ w, diff Z w ∂iid μ = variance Z μ := by
  have e : diff Z = fun w => (Z (w 0)^2 + Z (w 1)^2)/2 - Z (w 0)*Z (w 1) := by
    funext w
    unfold diff
    ring
  have a := (coord_lp μ hz 0).integrable_sq
  have b := (coord_lp μ hz 1).integrable_sq
  erw [e,integral_sub ((a.add b).div_const 2) (prod_int μ hz 0 1),
    integral_div,integral_add a b,indep_second μ mz,var_eq μ hz]
  have mz2 : Measurable (fun x => Z x ^ 2) := by fun_prop
  rw [coord_mean μ mz2,coord_mean μ mz2]
  ring

theorem mean_cost_diff (c : Cost X h) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    ∫ w, X (w 2) * diff Z w ∂iid μ = (∫ x, X x ∂μ) * variance Z μ := by
  have m : Measurable (fun p : α × α => (Z p.1 - Z p.2)^2/2) := by fun_prop
  have idp : IndepFun (fun w : ℕ → α => X (w 2)) (diff Z) (iid μ) :=
    ((indep μ).indepFun_prodMk (fun i => measurable_pi_apply i)
      0 1 2 (by decide) (by decide)).symm.comp c.meas m
  rw [idp.integral_mul' (c.meas.comp (measurable_pi_apply _)).aestronglyMeasurable
    (diff_int μ hz).aestronglyMeasurable, coord_mean μ c.meas,mean_diff μ mz hz]

theorem stopped_lp (c : Cost X h) (hm : 0 ≤ M) (hz : MemLp Z 2 μ) :
    MemLp (stopped X Z M) 2 (iid μ) := by
  have h0 (w) := Nat.zero_le (done X M w)
  have p := partition μ c hm h0 (fun n w => avg Z n w ^ 2)
    (fun n => (avg_lp μ hz n).integrable_sq)
  have i := partition μ c hm h0 (avg Z) (avg_int μ (hz.integrable one_le_two))
  exact (memLp_two_iff_integrable_sq i.1.aestronglyMeasurable).mpr p.1

/-- (5.3) needs only the weaker threshold M ≥ 2h, even for unbounded,
square-integrable rewards. -/
theorem stopped_var (c : Cost X h) (hm : 0 ≤ M) (hh : 2*h ≤ M) (mz : Measurable Z)
    (hz : MemLp Z 2 μ) :
    variance (stopped X Z M) (iid μ) =
      ∫ w, diff Z w / done X M w ∂iid μ := by
  have hl := two_lower c hm hh
  have p := partition μ c hm hl (fun n w => avg Z n w ^ 2)
    (fun n => (avg_lp μ hz n).integrable_sq)
  have q := partition μ c hm hl (fun n w => diff Z w / n)
    (fun n => (diff_int μ hz).div_const _)
  have r := total μ c hm hl (prod_int μ hz 0 1)
  have hw := unbiased μ c hm (show h ≤ M by linarith) mz (hz.integrable one_le_two)
  rw [var_eq _ (stopped_lp μ c hm hz),hw.2,←indep_second μ mz,r,q.2]
  unfold stopped
  rw [p.2,sub_eq_iff_eq_add,add_comm,←sum_add_distrib]
  exact sum_congr rfl fun _ hn => slice_second μ c hm (mem_Icc.mp hn).1 hz

#print axioms stopped_var

end
end FirstBatch.V
