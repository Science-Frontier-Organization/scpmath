import FirstBatch.IV.MainLocal

/-! # Uniform bounds at the integer observation times around the endpoint -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid

variable {b n i k : ℕ} {μ v : ℝ}

def center (b n : ℕ) (μ : ℝ) := drift b μ * Real.sqrt n

def centerCost (b : ℕ) (μ : ℝ) := 537 + μ * tolerance b

lemma centerCost_nonneg (b : ℕ) (hμ : 0 < μ) : 0 ≤ centerCost b μ :=
  add_nonneg (by norm_num) (mul_nonneg hμ.le (tolerance_pos _).le)

lemma shift_one (hμ : 0 < μ) (hi : inRange b n 1 i) :
    |μ * i - center b n μ| ≤ μ * tolerance b := by
  simpa [center] using shift_bound hμ.le hi

lemma centerCost_le (h : Absolute μ v) (hi : inRange b n 1 i) :
    |mean (mesh b n) i - center b n μ| ≤ centerCost b μ := by
  have hs := (Nat.pow_le_pow_left hi.1 3).trans (mesh_cube b n)
  exact (abs_sub_le _ (μ*i) _).trans (add_le_add (h.meanApprox _ _ (mesh_pos b n) hs)
    (shift_one h.strict.1 hi))

lemma level_law (hi : i ≤ horizon b n) (f : ℝ → ℝ) :
    (fineLaw b n).avg (fun S => f (level b n S i)) =
      (law (mesh b n) i).avg (fun S => f (Grid.F S)) :=
  avg_bits_restrict _ (window_mono le_rfl (Nat.mul_le_mul_right (mesh b n) hi))
    (fun S => f (Grid.F S))

lemma level_mean (hi : i ≤ horizon b n) :
    (fineLaw b n).avg (fun S => level b n S i) = mean (mesh b n) i :=
  level_law hi id

lemma obs_mean (h : Absolute μ v) (b n : ℕ) :
    |(fineLaw b n).avg (fun S => observed b n S n) - center b n μ| ≤ centerCost b μ := by
  obtain ⟨i,j,hi,hj,hl,hr⟩ := bracket b n (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  simp only [mul_one,Nat.floor_natCast] at hl hr
  have h₁ : (fineLaw b n).avg (fun S => level b n S i) ≤
      (fineLaw b n).avg (fun S => observed b n S n) :=
    (fineLaw b n).avg_mono fun _ _ =>
      logPacks_mono _ (inter_subset_inter (Subset.refl _) (window_mono le_rfl hl))
  have h₂ : (fineLaw b n).avg (fun S => observed b n S n) ≤
      (fineLaw b n).avg (fun S => level b n S j) :=
    (fineLaw b n).avg_mono fun _ _ =>
      logPacks_mono _ (inter_subset_inter (Subset.refl _) (window_mono le_rfl hr))
  rw [level_mean hi.1] at h₁
  rw [level_mean hj.1] at h₂
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (centerCost_le h hi),abs_le.mp (centerCost_le h hj)]

lemma fourthRoot_ge_one (hn : 0 < n) : 1 ≤ fourthRoot n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h)

lemma scale_level_le (hn : 0 < n) (hi : i ≤ horizon b n) :
    Real.sqrt i ≤ Real.sqrt (speed b + tolerance b) * fourthRoot n := by
  have h := (Nat.cast_le.mpr hi).trans (horizon_interval b n).2
  have hu : (1:ℝ) ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [fourthRoot,← Real.sqrt_mul (add_nonneg (speed_nonneg b) (tolerance_pos b).le)]
  refine Real.sqrt_le_sqrt (h.trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (tolerance_pos b).le hu)

lemma absMoment_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M i : ℕ, 0 < M → absMoment M i k ≤ C * (1+Real.sqrt i)^k := by
  obtain ⟨C,hC,h⟩ := centered_moments k
  refine ⟨1+C,by positivity,fun M i hm => ?_⟩
  rcases i.eq_zero_or_pos with rfl|hi
  · rw [absMoment,avg_zero,fluct,F_empty,mean_zero]
    simp only [sub_zero,abs_zero,Nat.cast_zero,Real.sqrt_zero,add_zero,one_pow,mul_one]
    exact (pow_le_one₀ (by norm_num) zero_le_one).trans (le_add_of_nonneg_right hC)
  · exact (h M hm i hi).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
      (by positivity) (by positivity))

lemma level_moments (h : Absolute μ v) (b k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, inRange b n 1 i →
      (fineLaw b n).avg (fun S => |level b n S i - center b n μ|^k) ≤
      C * (fourthRoot n)^k := by
  obtain ⟨C,hC,hc⟩ := absMoment_le k
  have hg := centerCost_nonneg b h.strict.1
  let d := 1+Real.sqrt (speed b + tolerance b)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨2^k*(C*d^k + (centerCost b μ)^k),by positivity,fun n hn i hi => ?_⟩
  rw [level_law hi.1 (fun x => |x - center b n μ|^k)]
  let c := center b n μ - mean (mesh b n) i
  have h₁ := FiniteLaw.avg_abs_pow_sub (law (mesh b n) i) (fluct (mesh b n) i)
    (hc _ _ (mesh_pos b n)) c
  have h₂ : |c| ≤ centerCost b μ := by rw [abs_sub_comm]; exact centerCost_le h hi
  have h₃ : 1 + Real.sqrt i ≤ d * fourthRoot n := by
    rw [show d = _ from rfl,add_mul,one_mul]
    exact add_le_add (fourthRoot_ge_one hn) (scale_level_le hn hi.1)
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.sqrt i) h₃ k
  rw [mul_pow] at h₄
  simp only [fluct,c,sub_sub_sub_cancel_right] at h₁
  refine h₁.trans ?_
  rw [mul_assoc,add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₄ hC)
    ((pow_le_pow_left₀ (abs_nonneg _) h₂ _).trans (le_mul_of_one_le_right (pow_nonneg hg _)
      (one_le_pow₀ (fourthRoot_ge_one hn))))) (by positivity)

end
end FirstBatch.IV.ClockGrid
