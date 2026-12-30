import FirstBatch.IV.CLTBlock

/-! # IV §4.1. Independent block replacement with a uniform finite bound -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {m M n J d : ℕ} {μ v K A : ℝ} {f : ℝ → ℝ}

lemma abs_triangle {x y z a b : ℝ} (p : |x-y| ≤ a) (q : |y-z| ≤ b) : |x-z| ≤ a+b :=
  (abs_sub_le _ _ _).trans (add_le_add p q)

lemma integral_distance {s c : ℝ} {f g : ℝ → ℝ} (hf : Integrable f (normal s))
    (hg : Integrable g (normal s)) (h : ∀ z, |f z - g z| ≤ c) :
    |(∫ z, f z ∂normal s) - (∫ z, g z ∂normal s)| ≤ c := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono (hf.sub hg).abs (integrable_const c) h).trans_eq (by simp)

theorem replace_blocks (h : Absolute μ v) (hf : Taylor f K) (hg : Growth 3 A) (ha : 0 ≤ A)
    (hM : 0 < M) (hd : n^3 ≤ M) (hn : 0 < n) (hm : m ≤ n) (hj : m ≤ d*J)
    (x : ℝ) :
    |windowAvg f μ v M n m x - gaussAvg f ((m:ℝ)/n) x| ≤
      J * (overhead K v / Real.sqrt n + cubic K A v * Real.sqrt ((d:ℝ)/n)^3) := by
  induction J generalizing m x with
  | zero =>
    have he : m = 0 := by simpa using hj
    simp [he,windowAvg,avg_zero,F_empty,scaled,gaussAvg,normal_zero]
  | succ J ih =>
    let b := min m d
    let a := m-b
    have hb : b ≤ d := min_le_right _ _
    have e : m = a+b := (Nat.sub_add_cancel (show b ≤ m from min_le_left _ _)).symm
    have haj : a ≤ d*J := by rw [Nat.mul_succ] at hj; unfold a b; omega
    have han : a ≤ n := by omega
    have hbn : b ≤ n := by omega
    let s := (b:ℝ)/n
    let t := (a:ℝ)/n
    let B := overhead K v / Real.sqrt n + cubic K A v * Real.sqrt ((d:ℝ)/n)^3
    let c := K * (129 / Real.sqrt (v*n))
    have small (y : ℝ) :
        |windowAvg f μ v M n b y - gaussAvg f s y| ≤ B - c := by
      rw [le_sub_iff_add_le,add_comm]
      refine (single_block h hf hg hM ((Nat.pow_le_pow_left hbn 3).trans hd) hn hbn y).trans ?_
      unfold B
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (cubic_nonneg hf.nonneg ha)
      gcongr
    have k₁ := split_error hf hM μ v n a b x
    have k₂ : |(law M a).avg (fun S => windowAvg f μ v M n b (x+scaled μ v n a (F S))) -
        ∫ z, windowAvg f μ v M n a (x+z) ∂normal s| ≤ B - c := by
      rw [← interchange hf.test]
      exact (FiniteLaw.abs_avg_sub_le _ _ _).trans (FiniteLaw.avg_le _ fun S _ => small _)
    have k₃ : |(∫ z, windowAvg f μ v M n a (x+z) ∂normal s) -
        gaussAvg f ((m:ℝ)/n) x| ≤ J * B := by
      have e' : (m:ℝ)/n = s+t := by rw [e,Nat.cast_add,add_div,add_comm]
      rw [e',← gaussAvg_add hf.test (by unfold s; positivity) (by unfold t; positivity)]
      exact integral_distance (windowAvg_integrable hf.test ..)
        (gaussAvg_integrable hf.test ..) fun z => ih han haj (x+z)
    have he := abs_triangle (abs_triangle k₁ k₂) k₃
    rw [← e] at he
    change |windowAvg f μ v M n m x - gaussAvg f ((m:ℝ)/n) x| ≤ (J.succ:ℝ) * B
    refine he.trans_eq ?_
    rw [Nat.cast_succ]
    unfold c
    ring

lemma block_width (hj : 0 < J) (hn : J ≤ n) :
    n ≤ (n/J+1)*J ∧ ((↑(n/J+1:ℕ) : ℝ)/n) ≤ 2/(J:ℝ) := by
  have hp := hj.trans_le hn
  have a := Nat.mod_add_div n J
  have b := Nat.mod_lt n hj
  constructor
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/J) J]
    omega
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (n/J+1)*J ≤ 2*n by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/J) J]
      omega)

/-- Two separate error scales, valid with any number J of available blocks. -/
theorem quantitative_clt (h : Absolute μ v) (hf : Taylor f K) (hg : Growth 3 A) (ha : 0 ≤ A)
    (hM : 0 < M) (hd : n^3 ≤ M) (hj : 0 < J) (hn : J ≤ n) (hm : m ≤ n) (x : ℝ) :
    |windowAvg f μ v M n m x - gaussAvg f ((m:ℝ)/n) x| ≤
      (J * overhead K v) / Real.sqrt n + 2 * cubic K A v * Real.sqrt (2/(J:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := block_width hj hn
  refine (replace_blocks h hf hg ha hM hd (hj.trans_le hn) hm (hm.trans h₁) x).trans ?_
  have c := cubic_nonneg (v := v) hf.nonneg ha
  calc
    _ ≤ J * (overhead K v / Real.sqrt n + cubic K A v * Real.sqrt (2/(J:ℝ))^3) := by gcongr
    _ = _ := by
      rw [pow_succ,Real.sq_sqrt (by positivity)]
      have hp : (J:ℝ) ≠ 0 := by positivity
      rw [mul_add,← mul_div_assoc]
      congr 1
      field_simp
      ring


end
end FirstBatch.IV.Grid
