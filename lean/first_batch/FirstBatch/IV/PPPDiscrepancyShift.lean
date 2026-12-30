import FirstBatch.IV.PPPMoments
import FirstBatch.IV.PowerBounds

/-! # Poisson shifts and integer moments, Appendix A.1

The elementary size-bias identity computes all needed factorial
moments, including at parameter zero. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {u : ℝ≥0} {k : ℕ}

lemma poisson_series {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hi : Integrable f (poissonMeasure u)) :
    HasSum (fun n => f n * poissonPMFReal u n) (∫ n, f n ∂poissonMeasure u) := by
  have ht : (∑' n, ENNReal.ofReal (f n) * poissonMeasure u {n}) ≠ ⊤ := by
    rw [← lintegral_countable']
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).mp hi.2).ne
  have he (n : ℕ) : (ENNReal.ofReal (f n) * poissonMeasure u {n}).toReal =
      f n * poissonPMFReal u n := by
    rw [poisson_singleton,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf n),
      ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  have hs : Summable (fun n => f n * poissonPMFReal u n) :=
    (ENNReal.summable_toReal ht).congr he
  rw [(integral_poisson_of_series u hf hs.hasSum).2]
  exact hs.hasSum

theorem poisson_shift (u : ℝ≥0) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hi : Integrable f (poissonMeasure u)) :
    Integrable (fun n : ℕ => (n:ℝ) * f (n-1)) (poissonMeasure u) ∧
    (∫ n : ℕ, (n:ℝ) * f (n-1) ∂poissonMeasure u) = u * (∫ n, f n ∂poissonMeasure u) := by
  apply integral_poisson_of_series u (fun n => mul_nonneg (Nat.cast_nonneg _) (hf _))
  rw [← hasSum_nat_add_iff' 1]
  have he (n : ℕ) : (↑(n+1 : ℕ) : ℝ) * f (n+1-1) * poissonPMFReal u (n+1) =
      u * (f n * poissonPMFReal u n) := by
    rw [Nat.add_sub_cancel,poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,he]
  exact (poisson_series hf hi).mul_left (u:ℝ)

theorem poisson_shift_two (u : ℝ≥0) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hi : Integrable f (poissonMeasure u)) :
    Integrable (fun n : ℕ => (n:ℝ) * ((n:ℝ)-1) * f (n-2)) (poissonMeasure u) ∧
    (∫ n : ℕ, (n:ℝ) * ((n:ℝ)-1) * f (n-2) ∂poissonMeasure u) =
      (u:ℝ)^2 * (∫ n, f n ∂poissonMeasure u) := by
  obtain ⟨h₁,h₂⟩ := poisson_shift u hf hi
  have h := poisson_shift u (f := fun n => (n:ℝ) * f (n-1))
    (fun n => mul_nonneg (Nat.cast_nonneg n) (hf _)) h₁
  have he (n : ℕ) : (n:ℝ) * ((↑(n-1 : ℕ) : ℝ) * f (n-1-1)) = n * ((n:ℝ)-1) * f (n-2) := by
    cases n with
    | zero => simp
    | succ n => simp [Nat.sub_sub,mul_assoc]
  simp only [he,h₂,← mul_assoc,← sq] at h
  exact h

/-- The stronger form with (1 + u)^(k-1) is useful for products. -/
def momentConst : ℕ → ℝ
  | 0 => 1
  | k+1 => 2^k * (momentConst k + 1)

lemma momentConst_nonneg (k : ℕ) : 0 ≤ momentConst k := by
  induction k with
  | zero => simp [momentConst]
  | succ k ih => rw [momentConst]; positivity

lemma shifted_power_bound {c : ℝ} (hc : 0 ≤ c)
    (hi : Integrable (fun n : ℕ => (n:ℝ)^k) (poissonMeasure u))
    (he : (∫ n : ℕ, (n:ℝ)^k ∂poissonMeasure u) ≤ momentConst k * (1+(u:ℝ))^k) :
    Integrable (fun n : ℕ => ((n:ℝ)+c)^k) (poissonMeasure u) ∧
    (∫ n : ℕ, ((n:ℝ)+c)^k ∂poissonMeasure u) ≤
      (2:ℝ)^k * (momentConst k + c^k) * (1+(u:ℝ))^k := by
  have hp (n : ℕ) : ((n:ℝ)+c)^k ≤ (2:ℝ)^k * ((n:ℝ)^k + c^k) := by
    simpa only [abs_of_nonneg hc,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
      abs_of_nonneg (add_nonneg (Nat.cast_nonneg n) hc)] using abs_add_pow_le n c k
  have hb := (hi.add (integrable_const (c^k))).const_mul ((2:ℝ)^k)
  have hi' : Integrable (fun n : ℕ => ((n:ℝ)+c)^k) (poissonMeasure u) := by
    refine hb.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp n
  refine ⟨hi',(integral_mono hi' hb hp).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (integrable_const _),integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add he (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right u.coe_nonneg)))

theorem poisson_power (u : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n:ℝ)^k) (poissonMeasure u) ∧
    (∫ n : ℕ, (n:ℝ)^k ∂poissonMeasure u) ≤ momentConst k * (1+(u:ℝ))^k ∧
    (0 < k → (∫ n : ℕ, (n:ℝ)^k ∂poissonMeasure u) ≤
      momentConst k * (u:ℝ) * (1+(u:ℝ))^(k-1)) := by
  induction k with
  | zero => simp [momentConst]
  | succ k ih =>
    obtain ⟨hi,he⟩ := shifted_power_bound zero_le_one ih.1 ih.2.1
    have hs := poisson_shift u (f := fun n => ((n:ℝ)+1)^k) (fun n => by positivity) hi
    have hp (n : ℕ) : (n:ℝ) * ((↑(n-1 : ℕ) : ℝ) + 1)^k = n ^ (k+1) := by
      cases n with
      | zero => simp
      | succ n => simp [pow_succ',Nat.cast_add]
    simp only [hp] at hs
    rw [one_pow,← momentConst] at he
    have h₁ : (∫ n : ℕ, (n:ℝ)^(k+1) ∂poissonMeasure u) ≤
        momentConst (k+1) * (u:ℝ) * (1+(u:ℝ))^k := by
      rw [hs.2,mul_comm (momentConst _),mul_assoc]
      exact mul_le_mul_of_nonneg_left he u.coe_nonneg
    refine ⟨hs.1,h₁.trans ?_,fun _ => h₁⟩
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (momentConst_nonneg _)) (by positivity)

def appendixConst (k : ℕ) := momentConst k * 2^(k-1)

theorem appendixA1 (u : ℝ≥0) (hk : 0 < k) :
    Integrable (fun n : ℕ => (n:ℝ)^k) (poissonMeasure u) ∧
    (∫ n : ℕ, (n:ℝ)^k ∂poissonMeasure u) ≤ appendixConst k * ((u:ℝ)+(u:ℝ)^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨hi,_,he⟩ := poisson_power u (j+1)
  refine ⟨hi,(he hk).trans ?_⟩
  have hm := abs_add_pow_le 1 (u:ℝ) j
  rw [abs_of_nonneg (by positivity),abs_one,abs_of_nonneg u.coe_nonneg,one_pow] at hm
  refine (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (momentConst_nonneg (j+1)) u.coe_nonneg)).trans_eq ?_
  rw [appendixConst,Nat.succ_sub_one,pow_succ (u:ℝ)]
  ring

end
end FirstBatch.IV.Poisson.PPP
