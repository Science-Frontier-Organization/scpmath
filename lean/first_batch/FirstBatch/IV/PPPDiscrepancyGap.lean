import FirstBatch.IV.PPPDiscrepancyPair

/-! # IV §5.3, (5.14): exact mean and integer moments for the unmatched count -/

namespace FirstBatch.IV.Poisson.Discrepancy
open MeasureTheory ProbabilityTheory PPP
open scoped NNReal unitInterval
noncomputable section

variable {k : ℕ}

def excess (n : ℕ) : ℝ := ↑(n-1 : ℕ)

lemma excess_nonneg (n : ℕ) : 0 ≤ excess n := Nat.cast_nonneg _

lemma excess_mean (q : I) :
    Integrable excess (poissonMeasure (rate q)) ∧
    (∫ n, excess n ∂poissonMeasure (rate q)) = rare q := by
  have he : excess = fun n : ℕ => (n:ℝ) - ({0}ᶜ : Set ℕ).indicator 1 n := by
    funext n
    cases n <;> simp [excess]
  have hm : MeasurableSet ({0}ᶜ : Set ℕ) := (measurableSet_singleton _).compl
  have ht : Integrable (({0}ᶜ : Set ℕ).indicator (1 : ℕ → ℝ)) (poissonMeasure (rate q)) :=
    (integrable_const (1:ℝ)).indicator hm
  obtain ⟨hi,h₁⟩ := poisson_first_moment (rate q)
  rw [he]
  refine ⟨hi.sub ht,?_⟩
  rw [integral_sub hi ht,h₁,integral_indicator_one hm,
    measureReal_compl (measurableSet_singleton _),poisson_empty,rare]
  simp [Measure.real,rate]
  ring

lemma rare_sq (q : I) : 2 * rare q ≤ (q:ℝ)^2 := by
  obtain ⟨hi,he⟩ := excess_mean q
  obtain ⟨h₁,h₂⟩ := poisson_shift_two (rate q) (f := fun _ => 1) (fun _ => zero_le_one)
    (integrable_const _)
  simp only [mul_one,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h₁ h₂
  have h (n : ℕ) : 2 * excess n ≤ (n:ℝ)*((n:ℝ)-1) := by
    rcases n with _ | _ | n
    · simp [excess]
    · simp [excess]
    · simp [excess]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h₃ := integral_mono (hi.const_mul 2) h₁ h
  rw [integral_const_mul,he,h₂] at h₃
  exact h₃

theorem excess_moment (q : I) (hk : 0 < k) :
    Integrable (fun n => excess n ^ k) (poissonMeasure (rate q)) ∧
    (∫ n, excess n ^ k ∂poissonMeasure (rate q)) ≤
      momentConst k * 2^(k-1) * (q:ℝ)^2 := by
  obtain ⟨hi,_,he⟩ := poisson_power (rate q) k
  obtain ⟨h₁,h₂⟩ := poisson_shift (rate q) (f := fun n => (n:ℝ)^k)
    (fun n => by positivity) hi
  have hb (n : ℕ) : excess n ^ k ≤ (n:ℝ) * excess n ^ k := by
    cases n with
    | zero => simp [excess,zero_pow hk.ne']
    | succ n => exact le_mul_of_one_le_left (pow_nonneg (excess_nonneg _) _) (by simp)
  have h₃ : Integrable (fun n => excess n ^ k) (poissonMeasure (rate q)) := by
    refine h₁.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (excess_nonneg n) _)]
    exact hb n
  refine ⟨h₃,(integral_mono h₃ h₁ hb).trans ?_⟩
  rw [h₂]
  refine (mul_le_mul_of_nonneg_left (he hk) (rate q).coe_nonneg).trans ?_
  have h₄ : 1 + (q:ℝ) ≤ 2 := by linarith [q.2.2]
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [q.2.1]) h₄ (k-1))
    (mul_nonneg (momentConst_nonneg k) q.2.1)
  exact (mul_le_mul_of_nonneg_left h₅ q.2.1).trans_eq (by ring)

lemma gap_power (hk : 0 < k) (x : Trial) :
    gap x ^ k = excess (count x) ^ k + rareSet.indicator (1 : Trial → ℝ) x := by
  rcases (Nat.eq_zero_or_pos (count x)) with hx | hx
  · cases hb : x.2 <;> simp [gap_of_zero hx,excess,hx,rareSet,bit_of_zero hx,hb,zero_pow hk.ne']
  · rw [gap_of_pos hx,Set.indicator_of_not_mem (show x ∉ rareSet from fun h => hx.ne' h.1),
      add_zero,excess,Nat.cast_sub hx,Nat.cast_one]

theorem gap_mean (q : I) :
    Integrable gap (trial q) ∧ (∫ x, gap x ∂trial q) = 2 * rare q := by
  obtain ⟨hi,he⟩ := excess_mean q
  have mi := (measurable_of_countable count).aemeasurable (μ := trial q)
  have me := (measurable_of_countable excess).aestronglyMeasurable (μ := (trial q).map count)
  have h₁ : Integrable (fun x => excess (count x)) (trial q) :=
    (integrable_map_measure me mi).mp (by rwa [trial_count])
  have h₂ : MeasurableSet rareSet := (Set.to_countable _).measurableSet
  have h₃ : Integrable (rareSet.indicator (1 : Trial → ℝ)) (trial q) :=
    (integrable_const (1:ℝ)).indicator h₂
  have hg : gap = fun x => excess (count x) + rareSet.indicator 1 x := by
    funext x
    simpa using gap_power Nat.one_pos x
  rw [hg]
  refine ⟨h₁.add h₃,?_⟩
  rw [integral_add h₁ h₃,← integral_map mi me,trial_count,he,integral_indicator_one h₂,
    trial_rare,two_mul]

theorem gap_mean_le (q : I) : (∫ x, gap x ∂trial q) ≤ (q:ℝ)^2 :=
  (gap_mean q).2.le.trans (rare_sq q)

def gapConst (k : ℕ) : ℝ := momentConst k * 2^(k-1) + 1

lemma gapConst_nonneg (k : ℕ) : 0 ≤ gapConst k := by
  have h := momentConst_nonneg k
  unfold gapConst
  positivity

/-- Equation (5.14), uniformly for the entire closed unit interval. -/
theorem gap_moment (q : I) (hk : 0 < k) :
    Integrable (fun x => gap x ^ k) (trial q) ∧
    (∫ x, gap x ^ k ∂trial q) ≤ gapConst k * (q:ℝ)^2 := by
  obtain ⟨hi,he⟩ := excess_moment q hk
  obtain ⟨h₁,h₂⟩ := pullback_bound (measurable_of_countable _) (trial_count q) hi he
  have hm : MeasurableSet rareSet := (Set.to_countable _).measurableSet
  have h₃ : Integrable (rareSet.indicator (1 : Trial → ℝ)) (trial q) :=
    (integrable_const (1:ℝ)).indicator hm
  simp only [gap_power hk]
  refine ⟨h₁.add h₃,?_⟩
  rw [integral_add h₁ h₃,integral_indicator_one hm,trial_rare,gapConst,add_mul,one_mul]
  exact add_le_add h₂ (by linarith [rare_sq q,sq_nonneg (q:ℝ)])

end
end FirstBatch.IV.Poisson.Discrepancy
