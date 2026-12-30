import FirstBatch.VI.Sublinear

/-! The two asymptotic scales of §6.4. We keep log(n+2), its natural
integer part, both natural floors and the real outer multipliers separate. -/
namespace FirstBatch.VI
open Filter Topology
noncomputable section

def power (θ : ℝ) (n : ℕ) := ⌊(n:ℝ)^θ⌋₊
def polylog (p n : ℕ) := digit n ^ p
variable {θ : ℝ}

theorem nat_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem log_top : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp nat_top

theorem log_pos (n : ℕ) (h : 1 < n) : 0 < Real.log (n:ℝ) :=
  Real.log_pos (by exact_mod_cast h)

theorem digit_eq (n : ℕ) : digit n = ⌊Real.logb 2 ((n:ℝ)+2)⌋₊ := by
  simpa [digit] using (Real.natFloor_logb_natCast 2 (n+2)).symm

theorem digit_top : Tendsto digit atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (2^t:ℕ)] with n hn
  exact (Nat.pow_le_iff_le_log (by decide : 1<2) (show n+2 ≠ 0 by omega)).mp (by omega)

theorem digit_ratio :
    Tendsto (fun n : ℕ => (digit n:ℝ) / Real.log n) atTop (𝓝 (1 / Real.log 2)) := by
  have addLim : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2) / Real.log n) atTop (𝓝 1) := by
    have v := (((Real.tendsto_log_comp_add_sub_log 2).comp nat_top).div_atTop log_top).add_const 1
    rw [zero_add] at v
    apply v.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have p := log_pos n hn
    simp only [Function.comp_apply]
    field_simp
  have btop : Tendsto (fun n : ℕ => Real.logb 2 ((n:ℝ)+2)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (g:=fun n => (n:ℝ)+2) (fun _ => by dsimp; linarith) nat_top)
  have floor := tendsto_nat_floor_div_atTop.comp btop
  have v := floor.mul (addLim.div_const (Real.log 2))
  rw [one_mul] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have p := log_pos n hn
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have r : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  rw [digit_eq]
  simp only [Function.comp_apply,Real.logb]
  field_simp
  ring

theorem power_top (ht : 0 < θ) : Tendsto (power θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ht).comp nat_top)

theorem power_ratio (ht : 0 < θ) :
    Tendsto (fun n : ℕ => (power θ n:ℝ) / (n:ℝ)^θ) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp ((tendsto_rpow_atTop ht).comp nat_top)

theorem factor_bound {f g : ℕ → ℕ} (gpos : ∀ᶠ n in atTop, 0 < g n)
    (h : Tendsto (fun n => (f n:ℝ) / g n) atTop (𝓝 0)) (d : ℕ) :
    ∀ᶠ n in atTop, d * f n ≤ g n := by
  have t := h.const_mul (d:ℝ)
  rw [mul_zero] at t
  filter_upwards [gpos,(tendsto_order.mp t).2 1 zero_lt_one] with n h0 h1
  rw [← mul_div_assoc,div_lt_one (by exact_mod_cast h0 : 0 < (g n:ℝ))] at h1
  exact_mod_cast h1.le

theorem power_grows (ht : 0 < θ) (hs : θ < 1) : Grows (power θ) := by
  constructor
  · apply factor_bound ((power_top ht).eventually (eventually_gt_atTop 0))
    have small := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero.comp nat_top
    have h := (digit_ratio.mul small).div (power_ratio ht) one_ne_zero
    rw [mul_zero,zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ),(power_top ht).eventually (eventually_gt_atTop 0)]
      with n hn hp
    have p := log_pos n hn
    simp only [Function.comp_apply]
    field_simp
    ring
  · apply factor_bound (eventually_gt_atTop (0:ℕ))
    have d := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp nat_top
    have h := (power_ratio ht).mul d
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have p : (0:ℝ)<n := by exact_mod_cast hn
    simp only [Function.comp_apply,neg_sub,Real.rpow_sub p,Real.rpow_one,id]
    field_simp

theorem polylog_grows {p : ℕ} (hp : 2 ≤ p) : Grows (polylog p) := by
  constructor
  · intro d
    filter_upwards [digit_top.eventually (eventually_ge_atTop d)] with n hn
    calc
      _ ≤ digit n * digit n := Nat.mul_le_mul_right _ hn
      _ = digit n ^ 2 := (pow_two _).symm
      _ ≤ _ := Nat.pow_le_pow_right (digit_pos n) hp
  · apply factor_bound (eventually_gt_atTop (0:ℕ))
    have small := (isLittleO_log_rpow_rpow_atTop (p:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp nat_top
    have h := (digit_ratio.pow p).mul small
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have q := log_pos n hn
    simp only [Function.comp_apply,Real.rpow_one,Real.rpow_natCast,polylog,Nat.cast_pow,div_pow,id]
    field_simp

theorem log_power (ht : 0 < θ) :
    Tendsto (fun n : ℕ => Real.log (power θ n) / Real.log n) atTop (𝓝 θ) := by
  have h := ((((power_ratio ht).log one_ne_zero).div_atTop log_top).add_const θ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),(power_top ht).eventually (eventually_gt_atTop 0)]
    with n hn hp
  have ln := log_pos n hn
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow pos]
  field_simp

theorem polylog_ratio (ht : 0 < θ) (p : ℕ) :
    Tendsto (ratio (polylog p) (power θ)) atTop (𝓝 (θ^p)) := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := ((digit_ratio.comp (power_top ht)).mul (log_power ht)).div digit_ratio (by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity : 1 / Real.log 2 ≠ 0)] at h
  refine (h.pow p).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),(power_top ht).eventually (eventually_gt_atTop 1)]
    with n hn hp
  have ln := log_pos n hn
  have lp := log_pos _ hp
  have d := digit_pos n
  simp only [ratio,Function.comp_apply,polylog,Nat.cast_pow,← div_pow]
  congr 1
  field_simp
  ring

#print axioms power_grows
#print axioms polylog_grows
#print axioms polylog_ratio
end
end FirstBatch.VI
