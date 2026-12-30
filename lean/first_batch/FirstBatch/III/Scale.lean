import FirstBatch.III.Powers

/-! # Fitting a covering to every sufficiently large binary dimension

Start from the next power of two above n. Each projective dimension uses
up m binary exponents and multiplies the number of colors by r/2^m. The
first crossing of the size constraint wastes at most one such factor. -/

noncomputable section
open Filter
namespace FirstBatch.III.Cover

private theorem window {C a : ℝ} (hc : 1 < C) (ha : 0 < a) (ha' : a < 1) :
    ∃ M : ℕ, ∀ n y : ℝ, 0 < n → n < y → y ≤ 2*n →
      ∃ l : ℕ, 0 < l ∧ l ≤ M ∧ C * (y*a^l) < n ∧ n ≤ (C/a) * (y*a^l) := by
  have hc₀ : 0 < C := zero_lt_one.trans hc
  obtain ⟨M,hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(2*C)) ha'
  rw [lt_div_iff₀ (by positivity)] at hm
  refine ⟨M,?_⟩
  intro n y hn hy hy'
  let P : ℕ → Prop := fun l => C * (y*a^l) < n
  have hM : P M := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hy' (pow_pos ha M).le) hc₀.le) ?_
    nlinarith only [mul_lt_mul_of_pos_right hm hn]
  have he : ∃ i, P i := ⟨M,hM⟩
  classical
  let l := Nat.find he
  have h : P l := Nat.find_spec he
  have hl : 0 < l := by
    by_contra! hz
    unfold P at h
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one] at h
    nlinarith
  refine ⟨l,hl,Nat.find_min' he hM,h,?_⟩
  have hp : n ≤ C * (y*a^(l-1)) :=
    le_of_not_gt (Nat.find_min he (show l-1 < l by omega))
  refine hp.trans_eq ?_
  conv_rhs => rw [show l = (l-1)+1 by omega,pow_succ]
  field_simp
  ring

theorem lengths {b : ℝ} (hb : 1 < b) :
    ∃ k m : ℕ, 0 < k ∧ 3^k ≤ 2^m ∧
    ∀ᶠ n : ℕ in atTop, ∃ l s : ℕ, 0 < l ∧
      (2^s * 2^m) * (3^k)^l ≤ n * (3^k - 1) ∧
      (n:ℝ) < b * (2^s * ((3:ℝ)^k)^l) := by
  obtain ⟨k,m,hk,hq,hb'⟩ := alphabets hb
  have hr : (1:ℝ) < 3^k := one_lt_pow₀ (by norm_num) hk.ne'
  have hr' : (0:ℝ) < 3^k - 1 := sub_pos.mpr hr
  let C := (2:ℝ)^m / (3^k-1)
  let a := (3:ℝ)^k / 2^m
  have hc : 1 < C := (one_lt_div hr').mpr (by linarith)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr hq
  have hcb : C/a < b := by
    rw [div_eq_mul_inv C]
    unfold a
    rw [inv_div]
    exact hb'
  obtain ⟨M,hM⟩ := window hc ha ha'
  refine ⟨k,m,hk,by exact_mod_cast hq.le,?_⟩
  filter_upwards [eventually_ge_atTop (2^(m*M))] with n hn
  have hn₀ : 0 < n := (show 0 < (2:ℕ)^(m*M) by positivity).trans_le hn
  let t := Nat.log 2 n + 1
  have ht : (n:ℝ) < 2^t := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have ht' : (2:ℝ)^t ≤ 2*n := by
    unfold t
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hn₀.ne') (by norm_num)
  obtain ⟨l,hl,hl',hx,hy⟩ := hM n (2^t) (by exact_mod_cast hn₀) ht ht'
  have hlt : m*l ≤ t := by
    refine (Nat.mul_le_mul_left m hl').trans ?_
    have h := Nat.log_mono_right (b := 2) hn
    rw [Nat.log_pow (by decide : 1 < 2)] at h
    exact h.trans (Nat.le_succ _)
  let s := t-m*l
  have he : (2:ℝ)^t*a^l = 2^s * ((3:ℝ)^k)^l := by
    unfold s a
    rw [div_pow,← pow_mul,pow_sub₀ _ (by norm_num) hlt]
    ring
  rw [he] at hx hy
  refine ⟨l,s,hl,?_,hy.trans_lt (mul_lt_mul_of_pos_right hcb (by positivity))⟩
  unfold C at hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ hr'] at hx
  have hh : (2:ℝ)^s * 2^m * ((3:ℝ)^k)^l ≤ (n:ℝ) * ((3:ℝ)^k-1) := by
    nlinarith only [hx]
  have hu : (1:ℕ) ≤ 3^k := Nat.one_le_pow _ _ (by decide)
  rw [show ((3:ℝ)^k-1) = ↑((3:ℕ)^k - 1) by rw [Nat.cast_sub hu]; norm_num] at hh
  exact_mod_cast hh

end FirstBatch.III.Cover
