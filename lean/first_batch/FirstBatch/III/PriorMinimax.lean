import FirstBatch.III.PriorRisk

/-! # The direct beta-prior proof of the squared-error assertion in Theorem 7

The equalizer has the same risk and Bayes risk for m>0. At m=0 the two
endpoints attain the midpoint rule's worst risk. This route uses no
stationary-point lower bound and works on unprojected decision laws.
-/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace FirstBatch.III.Prior

variable {L : ℝ} {m d : ℕ}

theorem raw_shrink (hL : 0 ≤ L) (m : ℕ) (t : Prob) :
    rawBern Loss.square L (binomialRule m) t =
      ENNReal.ofReal (L^2 * ((bern t).iid m).mean (fun w => (shrink w-t.val)^2)) := by
  rw [←Law.mean_mul,Law.mean,ENNReal.ofReal_sum_of_nonneg (fun w _ =>
    mul_nonneg (((bern t).iid m).nonneg w) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  refine sum_congr rfl fun w _ => ?_
  rw [binomialRule,expectedLoss_point,sqLoss_eq hL,ENNReal.ofReal_mul (((bern t).iid m).nonneg w),
    ENNReal.ofReal_mul (sq_nonneg _)]

/-- The unprojected rule is an equalizer at every positive sample size. -/
theorem equalizer (hL : 0 ≤ L) (hm : m ≠ 0) (t : Prob) :
    rawBern Loss.square L (binomialRule m) t =
      ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) := by
  rw [raw_shrink hL,shrink_risk t hm]
  congr 1
  ring

theorem empty_risk (hL : 0 ≤ L) (t : Prob) :
    rawBern Loss.square L (binomialRule 0) t = ENNReal.ofReal (L^2 * (1/2-t.val)^2) := by
  rw [raw_shrink hL,Law.iid_zero,shrink,if_pos rfl]

theorem rule_upper (hL : 0 ≤ L) (m : ℕ) (t : Prob) :
    rawBern Loss.square L (binomialRule m) t ≤
      ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) := by
  by_cases hm : m = 0
  · subst m
    rw [empty_risk hL]
    have e : (1/2-t.val)^2 ≤ (1:ℝ)/4 := by nlinarith [t.2.1,t.2.2]
    apply ENNReal.ofReal_le_ofReal
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left e (sq_nonneg L)
  exact (equalizer hL hm t).le

theorem bayes_equalizer (hL : 0 ≤ L) (m : ℕ) :
    bayesRisk L (binomialRule m) = ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) := by
  by_cases hm : m = 0
  · subst m
    rw [bayesRisk,prior,if_pos rfl,lintegral_map (risk_measurable _ _) parameter_measurable,
      endpoints_lintegral,empty_risk hL,empty_risk hL,
      parameter_eq (x := 0) ⟨le_rfl,zero_le_one⟩,parameter_eq (x := 1) ⟨zero_le_one,le_rfl⟩]
    have e : L^2 * (1/2-0)^2 = L^2 / 4 := by ring
    have f : L^2 * (1/2-1)^2 = L^2 / 4 := by ring
    rw [e,f,←two_mul,ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]
    norm_num
  simp [bayesRisk,equalizer hL hm]

/-- Both the Bayes risk and the excess over it, including infinite risks. -/
theorem bayes_identity (hL : 0 ≤ L) (A : BernRule m) :
    bayesRisk L A = ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) +
      ∑ w, predictive w * expectedLoss Loss.square L (shrink w) (A w) := by
  rw [decomposition hL A,bayes_equalizer hL]

theorem bayes_value (hL : 0 ≤ L) (m : ℕ) :
    (⨅ A : BernRule m, bayesRisk L A) =
      ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) := by
  rw [←bayes_equalizer hL]
  exact le_antisymm (iInf_le _ _) (le_iInf (bayes_optimal hL))

theorem average_le_worst (L : ℝ) (A : BernRule m) (π : Measure Prob) [IsProbabilityMeasure π] :
    (∫⁻ t, rawBern Loss.square L A t ∂π) ≤ ⨆ t, rawBern Loss.square L A t := by
  have h := lintegral_mono (μ := π)
    (f := fun t => rawBern Loss.square L A t)
    (g := fun _ => ⨆ t, rawBern Loss.square L A t) (fun t => le_iSup _ t)
  simpa using h

/-- No prior has larger optimal average risk. -/
theorem least_favorable (hL : 0 ≤ L) (m : ℕ) (π : Measure Prob) [IsProbabilityMeasure π] :
    (⨅ A : BernRule m, ∫⁻ t, rawBern Loss.square L A t ∂π) ≤
      ⨅ A : BernRule m, bayesRisk L A := by
  rw [bayes_value hL]
  exact iInf_le_of_le (binomialRule m)
    ((average_le_worst L _ π).trans (iSup_le (rule_upper hL m)))

/-- The Bayes lower bound for an arbitrary randomized estimator. -/
theorem lower (hL : 0 ≤ L) (A : BernRule m) :
    ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) ≤ ⨆ t, rawBern Loss.square L A t := by
  rw [←bayes_equalizer hL]
  exact (bayes_optimal hL A).trans (average_le_worst L A (prior m))

theorem bernoulli_minimax (hL : 0 ≤ L) (m : ℕ) :
    (⨅ A : BernRule m, ⨆ t, rawBern Loss.square L A t) =
      ENNReal.ofReal (L^2 / (4 * (1+Real.sqrt m)^2)) :=
  le_antisymm (iInf_le_of_le (binomialRule m) (iSup_le (rule_upper hL m)))
    (le_iInf (lower hL))

/-- Theorem 7 for both data models, via the least favorable prior and (11). -/
theorem theorem7_raw_square (hd : 1 ≤ d) (m : ℕ) (c : Cost) :
    (⨅ A : FullRule d m, ⨆ w, rawFull c Loss.square A w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) ∧
    (⨅ A : ParityRule d m, ⨆ w, rawParity c Loss.square A w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) := by
  obtain ⟨hf,hp⟩ := theorem7 hd m c Loss.square
  have he := bernoulli_minimax (show 0 ≤ Λ d from loss_nonneg _) m
  exact ⟨hf.trans he,hp.trans he⟩

end FirstBatch.III.Prior
