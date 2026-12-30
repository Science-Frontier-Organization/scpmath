import FirstBatch.III.PriorLaw

/-! # Conjugacy and prior predictive probabilities for the binary sample -/

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace FirstBatch.III.Prior

variable {m : ℕ}

def likelihood (w : Word m) (t : Prob) := ENNReal.ofReal ((bern t).iid m w)

lemma likelihood_measurable (w : Word m) : Measurable (likelihood w) := by
  unfold likelihood
  simp only [bern_likelihood]
  fun_prop

lemma likelihood_empty (w : Word 0) (t : Prob) : likelihood w t = 1 := by
  simp [likelihood,Law.iid_apply]

def predictive (w : Word m) : ℝ≥0∞ :=
  if m = 0 then 1 else
    ENNReal.ofReal (mass (postA w) (postB w) / mass (alpha m) (alpha m))

lemma predictive_pos (w : Word m) : 0 < predictive w := by
  unfold predictive
  split_ifs with h
  · exact one_pos
  · exact ENNReal.ofReal_pos.mpr (div_pos (mass_pos (post_pos h w).1 (post_pos h w).2)
      (mass_pos (alpha_pos h) (alpha_pos h)))

/-- The prior likelihood-weighted law equals the predictive probability of the
observed string times the law with the two updated beta parameters. -/
theorem update (w : Word m) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, likelihood w t * g t.val ∂prior m) =
      predictive w * ∫⁻ x, g x ∂posteriorLaw w := by
  have mf : Measurable (fun t : Prob => likelihood w t * g t.val) :=
    (likelihood_measurable w).mul (hg.comp measurable_subtype_coe)
  rw [prior,lintegral_map mf parameter_measurable,predictive,posteriorLaw]
  by_cases hm : m = 0
  · subst m
    simp only [if_true,likelihood_empty,one_mul,endpoints_lintegral]
    rw [parameter_eq (x := 0) ⟨le_rfl,zero_le_one⟩,
      parameter_eq (x := 1) ⟨zero_le_one,le_rfl⟩]
  have hp := mass_pos (post_pos hm w).1 (post_pos hm w).2
  have he : ENNReal.ofReal (mass (postA w) (postB w)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  have mc : Measurable (fun x => likelihood w (parameter x) * g (parameter x).val) :=
    mf.comp parameter_measurable
  rw [if_neg hm,if_neg hm,if_neg hm,betaLaw_lintegral _ _ mc,
    betaLaw_lintegral _ _ hg,ENNReal.ofReal_div_of_pos (mass_pos (alpha_pos hm) (alpha_pos hm)),
    ENNReal.div_eq_inv_mul,mul_assoc,←mul_assoc (ENNReal.ofReal (mass (postA w) (postB w))),
    ENNReal.mul_inv_cancel he ENNReal.ofReal_ne_top,one_mul]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := parameter_eq (Ioo_subset_Icc_self hx)
  have e := posterior w (parameter x) (by rw [h]; exact hx.1) (by rw [h]; exact hx.2)
  rw [h] at e
  rw [h,likelihood,←mul_assoc,←ENNReal.ofReal_mul (density_pos _ _ hx).le,e]

theorem predictive_eq (w : Word m) :
    predictive w = ∫⁻ t, likelihood w t ∂prior m := by
  simpa using (update w (g := fun _ => 1) measurable_const).symm

theorem predictive_total (m : ℕ) : ∑ w : Word m, predictive w = 1 := by
  simp_rw [predictive_eq]
  rw [←lintegral_finset_sum univ (fun w _ => likelihood_measurable w)]
  have e (t : Prob) : ∑ w : Word m, likelihood w t = 1 := by
    unfold likelihood
    rw [←ENNReal.ofReal_sum_of_nonneg (fun w _ => ((bern t).iid m).nonneg w),Law.total,
      ENNReal.ofReal_one]
  simp [e]

end FirstBatch.III.Prior
