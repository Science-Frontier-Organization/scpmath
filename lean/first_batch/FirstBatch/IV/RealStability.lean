import FirstBatch.IV.Dyadic
import FirstBatch.IV.TimeChange

/-! # A real-parameter slope lemma for nearly additive mean and variance -/

open Filter Topology

namespace FirstBatch.IV

noncomputable section

variable {f : ℝ → ℝ} {C L c : ℝ}

lemma residual_sqrt (hC : 0 ≤ C)
    (hf : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      |f (s+t) - f s - f t| ≤ C * Real.sqrt (s+t+1))
    (hl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ L)
    (hd : ∀ n : ℕ, |f n - c*n| ≤ 3*(C*Real.sqrt (n+1)))
    {t : ℝ} (ht : 1 ≤ t) :
    |f t - c*t| ≤ (8*C+|L|+|c|)*Real.sqrt t := by
  have ht' := zero_le_one.trans ht
  let n := ⌊t⌋₊
  let r := t-(n:ℝ)
  have hn : (n:ℝ) ≤ t := Nat.floor_le ht'
  have hr : 0 ≤ r := sub_nonneg.mpr hn
  have hr' : r ≤ 1 := by dsimp [r,n]; linarith [Nat.lt_floor_add_one t]
  have he : (n:ℝ)+r = t := by unfold r; ring
  have hh := hf n r (Nat.cast_nonneg _) hr
  rw [he] at hh
  have hs : 1 ≤ Real.sqrt t := (Real.le_sqrt zero_le_one ht').mpr (by simpa)
  have hu : Real.sqrt (t+1) ≤ 2*Real.sqrt t := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt ht']
    exact ⟨by positivity,by linarith⟩
  have hv : Real.sqrt (n+1) ≤ 2*Real.sqrt t := by
    exact (Real.sqrt_le_sqrt (add_le_add_right hn 1)).trans hu
  have hd' := (hd n).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv hC) (by norm_num : (0:ℝ) ≤ 3))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hu hC)
  have hl' := ((hl r hr hr').trans (le_abs_self L)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hs)
  have hc' : |c*r| ≤ |c| * Real.sqrt t := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hr'.trans hs) (abs_nonneg c)
  have hav : c*n+c*r = c*t := by rw [← mul_add,he]
  rw [abs_le] at hd' hh' hl' hc' ⊢
  constructor <;> linarith [hd'.1,hd'.2,hh'.1,hh'.2,hl'.1,hl'.2,hc'.1,hc'.2]

lemma slope_of_sqrt_error {D : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → |f t - c*t| ≤ D*Real.sqrt t) :
    Tendsto (fun t => f t / t) atTop (𝓝 c) := by
  have hu : Tendsto (fun t : ℝ => D / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_tends_infty
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ),hu.eventually (gt_mem_nhds hε)] with t ht he
  have ht' := zero_lt_one.trans_le ht
  rw [Real.dist_eq,div_sub' ht'.ne',mul_comm t,abs_div,abs_of_pos ht']
  refine (div_le_div_of_nonneg_right (h t ht) ht'.le).trans_lt ?_
  have hp := Real.sqrt_pos.mpr ht'
  rw [div_lt_iff₀ ht']
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp he) hp
  rw [mul_assoc,← sq,Real.sq_sqrt ht'.le] at hh
  exact hh

/-- Local boundedness and an additive defect of order √(s+t+1) give
a limiting slope on the positive real axis, including noninteger times. -/
theorem real_slope (hC : 0 ≤ C)
    (hf : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      |f (s+t) - f s - f t| ≤ C * Real.sqrt (s+t+1))
    (hl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ L) :
    ∃ c : ℝ, Tendsto (fun t => f t / t) atTop (𝓝 c) ∧
      ∀ t : ℝ, 1 ≤ t → |f t - c*t| ≤ (8*C+|L|+|c|)*Real.sqrt t := by
  let g := fun n : ℕ => C * Real.sqrt ((n:ℝ)+1)
  have hs (n : ℕ) : g (n+n) ≤ 3/2 * g n := by
    simp only [g,Nat.cast_add,← mul_assoc,mul_comm (3/2:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have he (a b : ℕ) : |f (a+b:ℕ) - f a - f b| ≤ g (a+b) := by
    rw [show g (a+b) = C * Real.sqrt (((a+b:ℕ):ℝ)+1) from rfl,Nat.cast_add]
    exact hf _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨c,_,hd⟩ := dyadic_stability (f := fun n => f n) hs he
  have ha := fun t ht => residual_sqrt (c := c) hC hf hl hd (t := t) ht
  exact ⟨c,slope_of_sqrt_error ha,ha⟩

end
end FirstBatch.IV
