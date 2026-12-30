import FirstBatch.IV.GridStats

/-! # Power inequalities for centered moments -/

open Filter Topology Finset

namespace FirstBatch.IV
noncomputable section

lemma abs_add_pow_le (x y : ℝ) (k : ℕ) :
    |x+y|^k ≤ (2:ℝ)^k * (|x|^k + |y|^k) := by
  rcases le_total |x| |y| with h | h
  · have h₁ : |x+y| ≤ 2*|y| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have h₁ : |x+y| ≤ 2*|x| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma abs_sub_pow_le (x y : ℝ) (k : ℕ) :
    |x-y|^k ≤ (2:ℝ)^k * (|x|^k + |y|^k) := by
  simpa [sub_eq_add_neg] using abs_add_pow_le x (-y) k

lemma power_perturb (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, |x+y|^k ≤ (5/4)*|x|^k + B*|y|^k := by
  have h : Tendsto (fun u : ℝ => (1+u)^k) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    have h' : Continuous (fun u : ℝ => (1+u)^k) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨u,hu,hu'⟩ := ((eventually_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 5/4)))).exists
  have h₁ : 0 < u := hu
  have h₂ : (1+u)^k ≤ 5/4 := le_of_lt hu'
  refine ⟨(1/u + 1)^k,by positivity,fun x y => ?_⟩
  by_cases hy : |y| ≤ u*|x|
  · have h₃ : |x+y| ≤ (1+u)*|x| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₃ k).trans ?_
    rw [mul_pow]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)
  · have hy' : |x| ≤ 1/u * |y| := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ h₁]
      linarith
    have h₃ : |x+y| ≤ (1/u+1)*|y| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₃ k).trans ?_
    rw [mul_pow]
    exact le_add_of_nonneg_left (by positivity)

namespace FiniteLaw

variable {Ω : Type*} (P : FiniteLaw Ω) (X : Ω → ℝ)

lemma power_of_lower {k j : ℕ} {C t : ℝ} (ht : 0 < t) (hj : j ≤ k)
    (h : P.avg (fun ω => |X ω|^k) ≤ C * t^k) :
    |P.avg (fun ω => X ω ^ j)| ≤ (1+C) * t^j := by
  refine (P.abs_avg_le _).trans ?_
  simp only [abs_pow]
  have he (x : ℝ) : |x|^j ≤ (1 + |x|^k/t^k)*t^j := by
    rw [← div_pow,← div_le_iff₀ (pow_pos ht j),← div_pow]
    rcases le_total (|x|/t) 1 with hl | hl
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (by positivity) hl) (by positivity)
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hl hj)
  refine (P.avg_mono fun ω _ => he (X ω)).trans ?_
  rw [avg_mul_const, avg_add, avg_const,avg_div]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((div_le_iff₀ (by positivity)).mpr h)) (by positivity)

lemma avg_abs_pow_sub {k : ℕ} {C : ℝ} (h : P.avg (fun ω => |X ω|^k) ≤ C) (z : ℝ) :
    P.avg (fun ω => |X ω-z|^k) ≤ (2:ℝ)^k * (C + |z|^k) := by
  refine (P.avg_mono fun ω _ => abs_sub_pow_le (X ω) z k).trans ?_
  rw [avg_const_mul,avg_add,avg_const]
  exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity)

end FiniteLaw

namespace Grid

variable {M a b : ℕ}

def fluct (M n : ℕ) (S : Config) := F S - mean M n
def moment (M n k : ℕ) := (law M n).avg (fun S => (fluct M n S)^k)
def absMoment (M n k : ℕ) := (law M n).avg (fun S => |fluct M n S|^k)

lemma moment_even {k : ℕ} (hk : Even k) (M n : ℕ) : moment M n k = absMoment M n k := by
  simp [moment,absMoment,hk.pow_abs]

@[simp] lemma moment_zero (M n : ℕ) : moment M n 0 = 1 := by simp [moment]
@[simp] lemma moment_one (M n : ℕ) : moment M n 1 = 0 := by
  simp [moment,fluct,FiniteLaw.avg_sub,mean]

lemma absMoment_two (M n : ℕ) : absMoment M n 2 = variance M n := by
  simp [absMoment,variance,FiniteLaw.var,FiniteLaw.centered,fluct,mean]

def defectFluct (M a b : ℕ) (S : Config) :=
  defect M a S - (mean M (a+b) - mean M a - mean M b)

def defectBound (k : ℕ) : ℝ := 2^k * ((k:ℝ)^k * 129 + 129^k)

lemma defectBound_nonneg (k : ℕ) : 0 ≤ defectBound k := by unfold defectBound; positivity

lemma defectFluct_moment (hM : 0 < M) (a b k : ℕ) :
    (law M (a+b)).avg (fun S => |defectFluct M a b S|^k) ≤ defectBound k := by
  have h : (law M (a+b)).avg (fun S => |defect M a S|^k) ≤ (k:ℝ)^k * 129 := by
    simp only [defect,abs_of_nonneg (cutDefect_nonneg _ _ _)]
    exact defect_moment (base_regular hM) 0 (a*M) ((a+b)*M) k
  refine (FiniteLaw.avg_abs_pow_sub _ _ h (mean M (a+b) - mean M a - mean M b)).trans ?_
  unfold defectBound
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (by positivity) (mean_error hM a b) k)) (by positivity)

end Grid
end
end FirstBatch.IV
