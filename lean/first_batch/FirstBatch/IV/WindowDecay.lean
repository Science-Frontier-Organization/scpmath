import FirstBatch.IV.WindowChargeMoment

/-! # Superpolynomial decay at the precise cutoff R = log²(n+2) -/

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n k : ℕ} {p : ℝ}

lemma discounted_radius (hb : 0 < b) (d n : ℕ) :
    ((n:ℝ)+2)^d * discount b (radius n) ≤ Real.exp (16*height b*(d:ℝ)^2) := by
  have hh := height_pos hb
  have hx : 0 < (n:ℝ)+2 := by positivity
  rw [discount,radius,← Real.exp_log hx,← Real.exp_nat_mul,← Real.exp_add,
    Real.log_exp,Real.exp_le_exp,← sub_eq_add_neg]
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.log (n+2) - 32*height b*d)]

lemma rapid_upper (hb : 0 < b) (hk : 0 < k) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      discount b (radius n) * chargeUpper b k n ≤ C * (((n:ℝ)+2)^K)⁻¹ ^ k := by
  obtain ⟨C,hC,h⟩ := charge_upper b hk
  let d := 2*k + K*k
  refine ⟨C * Real.exp (16*height b*(d:ℝ)^2),mul_nonneg hC (Real.exp_pos _).le,
    fun n => ?_⟩
  have hu : chargeUpper b k n ≤ C * ((n:ℝ)+2)^(2*k) := (h n).2
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (discount_pos _ _).le) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (discounted_radius hb d n) hC)
  unfold d
  rw [pow_add,pow_mul ((n:ℝ)+2) K k]
  exact le_of_eq (by ring)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem charge_lp (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (T : Measure (Sample b × Ω)), ExactCoupling b P T →
      MemLp (charge hb A n (radius n)) (ENNReal.ofReal p) T ∧
      eLpNorm (charge hb A n (radius n)) (ENNReal.ofReal p) T ≤
        ENNReal.ofReal (C * (((n:ℝ)+2)^K)⁻¹) := by
  let k := ⌈p⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  obtain ⟨C,hC,hc⟩ := rapid_upper hb hk K
  refine ⟨C^((k:ℝ)⁻¹),Real.rpow_nonneg hC _,fun n T hT => ?_⟩
  letI := hT.1
  have hu := charge_moment h hT hb n (radius n) hk
  exact real_lp_of_nat (charge_measurable h hb n _).aemeasurable (charge_nonneg _ _ _ _)
    hp (Nat.le_ceil p) (by positivity) hC hu.1 (hu.2.trans (hc n))

theorem charge_decay (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p)
    {T : ℕ → Measure (Sample b × Ω)} (hT : ∀ n, ExactCoupling b P (T n)) (K : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^K *
      (eLpNorm (charge hb A n (radius n)) (ENNReal.ofReal p) (T n)).toReal)
        atTop (𝓝 0) := by
  let d := ⌈K⌉₊
  obtain ⟨C,hC,hc⟩ := charge_lp h hb hp (d+1)
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => C / ((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ)^K ≤ ((n:ℝ)+2)^d := by
    refine (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil K)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc n _ (hT n)).2
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  refine (mul_le_mul h₂ he ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
  rw [pow_succ]
  have hx : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

end
end FirstBatch.IV.Windows
