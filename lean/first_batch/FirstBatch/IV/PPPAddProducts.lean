import FirstBatch.IV.PPPDiscrepancyMoment

/-! # Appendix A.4. Expansion (A.6) and the small-parameter coefficient -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℕ} {u v : ℝ≥0} {k : ℕ} {w : ℝ}

lemma bounded_appendixA1 (mU : Measurable U) (hU : P.map U = poissonMeasure u)
    (hu : (u:ℝ) ≤ w) (hk : 0 < k) :
    Integrable (fun ω => (U ω:ℝ)^k) P ∧
    (∫ ω, (U ω:ℝ)^k ∂P) ≤ appendixConst k * (w+w^k) := by
  obtain ⟨hi,he⟩ := appendixA1 u hk
  apply pullback_bound mU hU hi
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add hu (pow_le_pow_left₀ u.coe_nonneg hu _))
    (mul_nonneg (momentConst_nonneg k) (by positivity)))

lemma appendixA6_expansion (w : ℝ) (k : ℕ) :
    (w+w^k)^2 = w^2 + 2*w^(k+1) + w^(2*k) := by
  rw [pow_succ,pow_mul']
  ring

theorem appendixA6 (mU : Measurable U) (mV : Measurable V)
    (hU : P.map U = poissonMeasure u) (hV : P.map V = poissonMeasure v)
    (hUV : IndepFun U V P) (hu : (u:ℝ) ≤ w) (hv : (v:ℝ) ≤ w) (hk : 0 < k) :
    (∫ ω, ((U ω:ℝ)*(V ω:ℝ))^k ∂P) ≤ (appendixConst k)^2 * (w+w^k)^2 ∧
    (appendixConst k)^2 * (w+w^k)^2 =
      (appendixConst k)^2 * (w^2 + 2*w^(k+1) + w^(2*k)) := by
  obtain ⟨iU,eU⟩ := bounded_appendixA1 mU hU hu hk
  obtain ⟨iV,eV⟩ := bounded_appendixA1 mV hV hv hk
  have hm := measurable_of_countable (fun n : ℕ => (n:ℝ)^k)
  have h := hUV.comp hm hm
  refine ⟨?_,by rw [appendixA6_expansion]⟩
  simp only [mul_pow]
  have hu' : 0 ≤ appendixConst k * (w+w^k) :=
    (integral_nonneg (fun _ => by positivity)).trans eU
  refine (h.integral_mul_of_integrable iU iV).le.trans ?_
  rw [← mul_pow,sq]
  exact mul_le_mul eU eV (integral_nonneg (fun ω => pow_nonneg (Nat.cast_nonneg (V ω)) k)) hu'

/-- At w=1 the expression equals four for every exponent. -/
theorem coefficient_three_fails (k : ℕ) :
    ¬ ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w^2 + 2*w^(k+1) + w^(2*k) ≤ 3*w^2 := by
  intro h
  have he := h 1 zero_le_one le_rfl
  norm_num at he

theorem coefficient_four (hw : 0 ≤ w) (hw' : w ≤ 1) (hk : 0 < k) :
    w^2 + 2*w^(k+1) + w^(2*k) ≤ 4*w^2 := by
  have hp : w^k ≤ w := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hw (pow_le_one₀ hw hw')
  rw [← appendixA6_expansion]
  exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hp) 2).trans_eq (by ring)

/-- A single estimate also treats w>1, with the same coefficient. -/
theorem coefficient_four_uniform (hw : 0 ≤ w) (hk : 0 < k) :
    w^2 + 2*w^(k+1) + w^(2*k) ≤ 4*w^2*(1+w)^(2*k-2) := by
  have h₁ : w ≤ w*(1+w)^(k-1) :=
    le_mul_of_one_le_right hw (one_le_pow₀ (le_add_of_nonneg_right hw))
  have h₂ : w^k ≤ w*(1+w)^(k-1) := by
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hw (le_add_of_nonneg_left (a := w) zero_le_one) (k-1)) hw
    rwa [← pow_succ',Nat.sub_add_cancel hk] at he
  rw [← appendixA6_expansion,show 2*k-2 = 2*(k-1) by omega,pow_mul']
  exact (pow_le_pow_left₀ (by positivity) (add_le_add h₁ h₂) 2).trans_eq (by ring)

end
end FirstBatch.IV.Poisson.PPP
