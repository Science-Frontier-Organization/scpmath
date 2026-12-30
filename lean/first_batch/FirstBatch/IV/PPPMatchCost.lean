import FirstBatch.IV.PPPMatchMean

/-! # Lemma 5.5: the count and the cost of independent additions -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal
noncomputable section

variable {b k : ℕ} {R p : ℝ}

/-- Equation (5.23). -/
def extraMean (b n : ℕ) (R : ℝ) :=
  ∑ i ∈ Icc 1 n, ∑ j ∈ admissible b i R, (width b j * width b i - (b:ℝ)/i)

/-- The actual random number of new items. -/
def T₂ (b n : ℕ) (R : ℝ) := items (added b n R) Set.univ

lemma measurable_T₂ (b n : ℕ) (R : ℝ) : Measurable (T₂ b n R) :=
  items_measurable _ MeasurableSet.univ

lemma T₂_eq (b n : ℕ) (R : ℝ) (ω : Sample) :
    T₂ b n R ω = ∑ i ∈ Icc 1 n, ∑ j ∈ admissible b i R, (ω (.inr (i,j))).1.1 := by
  rw [T₂,items,added,sum_map,sum_pairs]
  simp [PPP.rowTally,PPP.hit,row]

lemma extraMean_nonneg (hb : 0 < b) (n : ℕ) (R : ℝ) : 0 ≤ extraMean b n R :=
  sum_nonneg fun i _ => matchCost_nonneg hb i R

lemma extraMean_eq (hb : 0 < b) (n : ℕ) (R : ℝ) :
    amount (data b R) (added b n R) Set.univ = extraMean b n R := by
  rw [added_amount hb,sum_pairs]
  simp [measureReal_univ_eq_one,extraMean,target]

/-- The extra count has an exact Poisson law, under the same probability
measure as the original pointers and their short-slot counts. -/
theorem T₂_law (hb : 0 < b) (n : ℕ) (R : ℝ) :
    (prob b R).map (T₂ b n R) = poissonMeasure (extraMean b n R).toNNReal := by
  rw [prob,T₂,items_law _ _ MeasurableSet.univ,extraMean_eq hb]

theorem T₂_mean (hb : 0 < b) (n : ℕ) (R : ℝ) :
    Integrable (fun ω => (T₂ b n R ω:ℝ)) (prob b R) ∧
    (∫ ω, (T₂ b n R ω:ℝ) ∂prob b R) = extraMean b n R := by
  have m := (measurable_T₂ b n R).aemeasurable (μ := prob b R)
  have f := (measurable_of_countable (fun i : ℕ => (i:ℝ))).aestronglyMeasurable
    (μ := (prob b R).map (T₂ b n R))
  refine ⟨(integrable_map_measure f m).mp ?_,?_⟩
  · rw [T₂_law hb]
    exact (PPP.poisson_first_moment _).1
  · rw [← integral_map m f,T₂_law hb,(PPP.poisson_first_moment _).2,
      Real.coe_toNNReal _ (extraMean_nonneg hb n R)]

/-- The quantitative estimate in (5.24), valid for every cutoff. -/
theorem extraMean_le (b n : ℕ) (hR : 0 ≤ R) :
    extraMean b n R ≤ R^2/4 * (1+Real.log (n+1)) :=
  match_total_le b n hR

theorem extraMean_cutoff (b n : ℕ) :
    extraMean b n (cutoff n) ≤ scale n ^ 5 := by
  refine (extraMean_le b n (show 0 ≤ cutoff n from sq_nonneg _)).trans ?_
  have h : 0 ≤ Real.log ((n:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [cutoff,← pow_mul,show 2*2 = 4 by rfl,pow_succ (scale n) 4]
  refine mul_le_mul ?_ (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
    (add_nonneg zero_le_one (Real.log_nonneg (by simp))) (by positivity)
  exact (div_le_self (by positivity) (by norm_num)).trans
    (pow_le_pow_left₀ h (le_add_of_nonneg_left zero_le_one) _)

def costConst (k : ℕ) : ℝ := PPP.appendixConst k * 2

lemma costConst_nonneg (k : ℕ) : 0 ≤ costConst k :=
  mul_nonneg (mul_nonneg (PPP.momentConst_nonneg _) (by positivity)) (by positivity)

theorem T₂_moment (hb : 0 < b) (n : ℕ) (hk : 0 < k) :
    Integrable (fun ω => (T₂ b n (cutoff n) ω:ℝ)^k) (prob b (cutoff n)) ∧
    (∫ ω, (T₂ b n (cutoff n) ω:ℝ)^k ∂prob b (cutoff n)) ≤
      costConst k * (scale n ^ 5)^k := by
  obtain ⟨hi,he⟩ := PPP.appendixA1 (extraMean b n (cutoff n)).toNNReal hk
  obtain ⟨hi',he'⟩ := PPP.pullback_bound (measurable_T₂ b n _) (T₂_law hb n _) hi he
  have hh := extraMean_cutoff b n
  have hn := extraMean_nonneg hb n (cutoff n)
  rw [Real.coe_toNNReal _ hn] at he'
  refine ⟨hi',he'.trans ?_⟩
  rw [costConst,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hh.trans (le_self_pow₀ (one_le_pow₀ (scale_one _)) hk.ne'))
      (pow_le_pow_left₀ hn hh _))
    (mul_nonneg (PPP.momentConst_nonneg _) (by positivity))

/-- Lemma 5.5 with the same logarithmic exponent 5 at every real order. -/
theorem lemma55 (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (fun ω => (T₂ b n (cutoff n) ω:ℝ)) (ENNReal.ofReal p) (prob b (cutoff n)) ∧
    eLpNorm (fun ω => (T₂ b n (cutoff n) ω:ℝ)) (ENNReal.ofReal p) (prob b (cutoff n)) ≤
      ENNReal.ofReal (costConst ⌈p⌉₊ ^ ((⌈p⌉₊:ℕ):ℝ)⁻¹ * (1+Real.log ((n:ℝ)+2))^5) := by
  let k := ⌈p⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have hp' : ENNReal.ofReal p ≤ (k:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
  obtain ⟨hi,he⟩ := T₂_moment hb n hk
  let X := fun ω => (T₂ b n (cutoff n) ω:ℝ)
  have hn (ω) : 0 ≤ X ω := Nat.cast_nonneg _
  have hm : MemLp X (k:ℝ≥0∞) (prob b (cutoff n)) :=
    PPP.positive_memLp ((measurable_of_countable _).comp (measurable_T₂ _ _ _)) hn hk hi
  refine ⟨hm.mono_exponent hp',
    (eLpNorm_le_eLpNorm_of_exponent_le hp' hm.aestronglyMeasurable).trans ?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (hn _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (hn ω) k)
    he (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq ?_
  rw [Real.mul_rpow (costConst_nonneg k) (pow_nonneg (pow_nonneg (scale_nonneg n) _) _),
    Real.pow_rpow_inv_natCast (pow_nonneg (scale_nonneg n) _) hk.ne']
  rfl

end
end FirstBatch.IV.Poisson.Marked
