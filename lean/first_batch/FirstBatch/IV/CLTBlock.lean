import FirstBatch.IV.CLTSplit

/-! # IV §4.1. Replacing one small block by a Gaussian with the corresponding time length -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {m M n : ℕ} {μ v K A : ℝ} {f : ℝ → ℝ}

lemma Taylor.gaussian (h : Taylor f K) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |gaussAvg f t x - (f x + deriv (deriv f) x / 2 * t)| ≤
      K * (Real.sqrt t ^ 3 * normalThird) := by
  have hi : Integrable id (normal t) := by simpa using normal_integrable_pow t 1
  have hh := h.average (x := x) hi (normal_integrable_pow t 2)
    (normal_integrable_abs_pow t 3) (h.test.integrable (by fun_prop)) (normal_moments ht).1
  simpa only [id_eq,gaussAvg,(normal_moments ht).2,normal_third ht] using hh

def centeredAvg (f : ℝ → ℝ) (M m : ℕ) (r x : ℝ) :=
  (law M m).avg fun S => f (x + fluct M m S / r)

lemma Taylor.centered (h : Taylor f K) (M m : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    |centeredAvg f M m r x - (f x + deriv (deriv f) x / 2 * (variance M m / r^2))| ≤
      K * (absMoment M m 3 / r^3) := by
  have he : (∫ S, fluct M m S / r ∂(law M m).toMeasure) = 0 := by
    rw [FiniteLaw.integral_eq,FiniteLaw.avg_div]
    change (law M m).avg ((law M m).centered F) / r = 0
    rw [FiniteLaw.avg_centered,zero_div]
  have ha := h.average (x := x) (X := fun S => fluct M m S / r)
    ((law M m).integrable _) ((law M m).integrable _) ((law M m).integrable _)
      ((law M m).integrable _) he
  simp only [FiniteLaw.integral_eq,div_pow,abs_div,abs_of_nonneg hr,FiniteLaw.avg_div] at ha
  exact ha

lemma shift_error (h : Absolute μ v) (hf : Taylor f K)
    (hM : 0 < M) (hm : m^3 ≤ M) (n : ℕ) (x : ℝ) :
    |windowAvg f μ v M n m x - centeredAvg f M m (Real.sqrt (v*n)) x| ≤
      K * (537 / Real.sqrt (v*n)) := by
  refine (FiniteLaw.abs_avg_sub_le _ _ _).trans (FiniteLaw.avg_le _ ?_)
  intro S _
  refine (hf.lip _ _).trans ?_
  have e : x + scaled μ v n m (F S) - (x + fluct M m S / Real.sqrt (v*n)) =
      (mean M m - μ*m) / Real.sqrt (v*n) := by unfold scaled fluct; ring
  rw [e,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (h.meanApprox m M hM hm) (Real.sqrt_nonneg _)) hf.nonneg

lemma block_variance_error (h : Absolute μ v) (hM : 0 < M) (hd : m^3 ≤ M)
    (hn : 0 < n) (hm : m ≤ n) :
    |variance M m / Real.sqrt (v*n)^2 - (m:ℝ) / n| ≤
      462000 / v / Real.sqrt n := by
  have hv := h.strict.2.2
  have hp : (0:ℝ) < n := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have e : variance M m / Real.sqrt (v*n)^2 - (m:ℝ)/n =
      (variance M m - v*m)/(v*n) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [e,abs_div,abs_of_pos (by positivity : 0 < v*(n:ℝ))]
  calc
    _ ≤ (462000 * Real.sqrt n) / (v*n) := by
      gcongr
      exact (h.varApprox m M hM hd).trans (by gcongr)
    _ = _ := by
      field_simp
      rw [show 462000 * Real.sqrt n * (v * Real.sqrt n) = 462000 * (v * Real.sqrt n^2) by ring,
        Real.sq_sqrt hp.le]

lemma third_error (hg : Growth 3 A) (hM : 0 < M) (hv : 0 < v)
    (n m : ℕ) : absMoment M m 3 / Real.sqrt (v*n)^3 ≤
      A / Real.sqrt v ^ 3 * Real.sqrt ((m:ℝ)/n)^3 := by
  have h : absMoment M m 3 ≤ A * Real.sqrt m ^ 3 := by
    rcases eq_or_ne m 0 with rfl|hp
    · simp [absMoment,avg_zero,fluct,F_empty]
    exact hg M hM m (Nat.pos_of_ne_zero hp)
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ Real.sqrt (v*n)^3)).trans_eq ?_
  rw [Real.sqrt_mul hv.le,Real.sqrt_div (Nat.cast_nonneg _),mul_pow,div_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def overhead (K v : ℝ) := K * (666 / Real.sqrt v + 462000 / v)
def cubic (K A v : ℝ) := K * (A / Real.sqrt v ^ 3 + normalThird)

lemma overhead_nonneg (hK : 0 ≤ K) (hv : 0 ≤ v) : 0 ≤ overhead K v := by
  unfold overhead
  positivity

lemma cubic_nonneg (hK : 0 ≤ K) (hA : 0 ≤ A) : 0 ≤ cubic K A v := by
  have := normalThird_nonneg
  unfold cubic
  positivity

/-- Cost includes the adjacent cut, which allows direct summation over blocks. -/
theorem single_block (h : Absolute μ v) (hf : Taylor f K) (hg : Growth 3 A)
    (hM : 0 < M) (hd : m^3 ≤ M) (hn : 0 < n) (hm : m ≤ n) (x : ℝ) :
    K * (129 / Real.sqrt (v*n)) +
      |windowAvg f μ v M n m x - gaussAvg f ((m:ℝ)/n) x| ≤
      overhead K v / Real.sqrt n + cubic K A v * Real.sqrt ((m:ℝ)/n)^3 := by
  have hv := h.strict.2.2
  have h₁ := shift_error h hf hM hd n x
  have h₂ := (hf.centered M m (Real.sqrt_nonneg (v*n)) x).trans
    (mul_le_mul_of_nonneg_left (third_error hg hM hv n m) hf.nonneg)
  have h₃ : |(f x + deriv (deriv f) x / 2 * (variance M m / Real.sqrt (v*n)^2)) -
      (f x + deriv (deriv f) x / 2 * ((m:ℝ)/n))| ≤ K * (462000/v / Real.sqrt n) := by
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact mul_le_mul (hf.second x) (block_variance_error h hM hd hn hm) (abs_nonneg _) hf.nonneg
  have h₄ := hf.gaussian (show (0:ℝ) ≤ (m:ℝ)/n by positivity) x
  rw [abs_sub_comm] at h₄
  have join {x y z a b : ℝ} (p : |x-y| ≤ a) (q : |y-z| ≤ b) : |x-z| ≤ a+b :=
    (abs_sub_le _ _ _).trans (add_le_add p q)
  refine (add_le_add le_rfl (join (join h₁ h₂) (join h₃ h₄))).trans_eq ?_
  rw [Real.sqrt_mul hv.le]
  unfold overhead cubic
  simp only [div_eq_mul_inv,mul_inv]
  ring


end
end FirstBatch.IV.Grid
