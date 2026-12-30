import FirstBatch.IV.AppendixColorGroup

/-! # Appendix C.3. Summing (C.10) at a fixed pair of endpoint types -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset ClockGrid Collision PPP Discrepancy
open scoped ENNReal NNReal Classical
noncomputable section

def single (b k : ℕ) : ℝ :=
  (productConst k / collisionConst k) * singleConst b k

def combined (b k : ℕ) : ℝ := positiveConst k * ((single b 1)^k + single b k)

lemma single_pos (b k : ℕ) : 0 ≤ single b k :=
  mul_nonneg (div_nonneg (productConst_nonneg _) (collisionConst_nonneg _)) (single_nonneg ..)

lemma combined_pos (b k : ℕ) : 0 ≤ combined b k :=
  mul_nonneg (positiveConst_nonneg _) (add_nonneg (pow_nonneg (single_pos ..) _) (single_pos ..))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {b n k : ℕ}

lemma bound_le_w (b : ℕ) (i : Cell n) : bound b (cutoff n) i ≤ w b n i := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg _)
  unfold cutoff scale
  linarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]

lemma sum_cells (h : Process P A volume) (hb : 0 < b) (n : ℕ) (s t : Bool) (hk : 0 < k) :
    (∑ i : Cell n, ∫ z, mixed A b (cutoff n) s t i z ^ k ∂P.prod (marks (Edge n))) ≤
      single b k * (scale n ^ 5)^k := by
  have hc : 0 < collisionConst k := by
    have hm := momentConst_nonneg (2*k-2)
    unfold collisionConst
    positivity
  rw [single,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_budget b n hk)
    (div_nonneg (productConst_nonneg _) hc.le))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hp := productConst_nonneg k
  have hz : 0 ≤ bound b (cutoff n) i := by
    have h₁ := coeff_nonneg b
    unfold bound cutoff
    positivity
  have hw := bound_le_w b i
  refine (equationC10 h hb (sq_nonneg (Real.log ((n:ℝ)+2))) s t i hk).2.trans ?_
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hw _) hp)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hw) _)
    (by positivity) (by positivity)

def group (A : ℕ → Ω → Cloud) (b n : ℕ) (s t : Bool) (z : Ω × Marks (Edge n)) :=
  ∑ i : Cell n, mixed A b (cutoff n) s t i z

omit [IsProbabilityMeasure P] in
lemma group_measurable (h : Process P A volume) (b n : ℕ) (s t : Bool) :
    Measurable (group A b n s t) :=
  Finset.measurable_sum _ fun i _ => mixed_measurable h b _ s t i

omit [MeasurableSpace Ω] in
lemma group_nonneg (A : ℕ → Ω → Cloud) (b n : ℕ) (s t : Bool) (z : Ω × Marks (Edge n)) :
    0 ≤ group A b n s t z := sum_nonneg fun _ _ => mixed_nonneg ..

theorem group_moment (h : Process P A volume) (hb : 0 < b) (n : ℕ) (s t : Bool) (hk : 0 < k) :
    Integrable (fun z => group A b n s t z ^ k) (P.prod (marks (Edge n))) ∧
    (∫ z, group A b n s t z ^ k ∂P.prod (marks (Edge n))) ≤ combined b k * (scale n ^ 5)^k := by
  obtain ⟨hi,hu⟩ := positive_sum_bound univ (mixed_measurable h b (cutoff n) s t)
    (mixed_nonneg A b (cutoff n) s t) (mixed_indep h b n (cutoff n) s t) hk
    (fun i _ => (equationC10 h hb (sq_nonneg (Real.log ((n:ℝ)+2))) s t i hk).1)
  refine ⟨hi,hu.trans ?_⟩
  have h₁ := sum_cells h hb n s t (show 0 < 1 by decide)
  simp only [pow_one] at h₁
  rw [combined,mul_assoc,add_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (sum_nonneg fun i _ => integral_nonneg (mixed_nonneg A b (cutoff n) s t i)) h₁ k)
    (sum_cells h hb n s t hk)) (positiveConst_nonneg _)

end
end FirstBatch.IV.Poisson.ItemColor
