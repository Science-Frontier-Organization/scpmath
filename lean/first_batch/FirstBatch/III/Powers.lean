import FirstBatch.III.Cube
import Mathlib.Topology.Sequences

/-! # Nearby powers of two and three

Normalized powers of three stay in [1,2]. Two close terms give a quotient
near one. If this approximation comes from the wrong side, powers of the
quotient until the first crossing of two give one from the desired side. -/

noncomputable section
namespace FirstBatch.III.Cover

private theorem distinct {k : ℕ} (hk : 0 < k) (m : ℕ) : (3:ℝ)^k ≠ 2^m := by
  intro h
  have h' : (3:ℕ)^k = 2^m := by exact_mod_cast h
  have hc : Nat.Coprime (3^k) (2^m) := ((show Nat.Coprime 3 2 by decide).pow_left k).pow_right m
  rw [← h',Nat.coprime_self] at hc
  exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hk.ne').ne hc.symm

private def mantissa (i : ℕ) : ℝ := (3:ℝ)^i / 2^Nat.log 2 (3^i)

private theorem mantissa_mem (i : ℕ) : mantissa i ∈ Set.Icc (1:ℝ) 2 := by
  unfold mantissa
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity),
    mul_comm (2:ℝ),← pow_succ]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (show (3:ℕ)^i ≠ 0 by positivity)
  · exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^i)).le

private theorem mantissa_quotient {i j : ℕ} (h : i ≤ j) :
    mantissa j * (2:ℝ)^(Nat.log 2 (3^j) - Nat.log 2 (3^i)) = (3:ℝ)^(j-i) * mantissa i := by
  have hm : Nat.log 2 (3^i) ≤ Nat.log 2 (3^j) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h)
  unfold mantissa
  rw [pow_sub₀ _ (by norm_num) hm, pow_sub₀ _ (by norm_num) h]
  field_simp

theorem nearby {ε : ℝ} (hε : 0 < ε) :
    ∃ k m : ℕ, 0 < k ∧ (3:ℝ)^k < 2^m ∧ (2:ℝ)^m < (1+ε)*3^k := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨_,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq mantissa_mem
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff'.mp hc.cauchySeq δ hδ
  have hclose := hi (i+1) (Nat.le_succ i)
  rw [Real.dist_eq,abs_lt] at hclose
  let a := φ i
  let b := φ (i+1)
  let m := Nat.log 2 (3^b) - Nat.log 2 (3^a)
  let k := b-a
  have hab : a < b := hφ (Nat.lt_succ_self _)
  have hk : 0 < k := Nat.sub_pos_of_lt hab
  have ha := (mantissa_mem a).1
  have hb := (mantissa_mem b).1
  change -δ < mantissa b - mantissa a ∧ mantissa b - mantissa a < δ at hclose
  have he : mantissa b * (2:ℝ)^m = 3^k * mantissa a := mantissa_quotient hab.le
  rcases lt_or_gt_of_ne (distinct hk m) with h | h
  · refine ⟨k,m,hk,h,?_⟩
    have h₁ : mantissa a < (1+ε) * mantissa b := by
      nlinarith only [hclose.1,min_le_left ε 1, mul_le_mul_of_nonneg_left hb hε.le]
    apply (mul_lt_mul_left (show 0 < mantissa b by linarith)).mp
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_left h₁ (show (0:ℝ) < 3^k by positivity)]
  · let u := (3:ℝ)^k / 2^m
    have hu : 1 < u := (one_lt_div (by positivity)).mpr h
    have hu' : u < 1+δ := by
      have h₁ : mantissa b < (1+δ)*mantissa a := by
        nlinarith only [hclose.2, mul_le_mul_of_nonneg_left ha hδ.le]
      apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^m)).mpr
      apply (mul_lt_mul_right (show 0 < mantissa a by linarith)).mp
      rw [← he]
      nlinarith only [mul_lt_mul_of_pos_right h₁ (show (0:ℝ) < 2^m by positivity)]
    obtain ⟨p,hp,hp'⟩ := exists_nat_pow_near (by norm_num : 1 ≤ (2:ℝ)) hu
    rw [pow_succ] at hp'
    have hpos : 0 < p := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,pow_zero,one_mul] at hp'
      linarith [show δ ≤ 1 from min_le_right ..]
    have hk' := Nat.mul_pos hk hpos
    have he' : u^p = (3:ℝ)^(k*p)/2^(m*p) := by rw [pow_mul,pow_mul,← div_pow]
    have hp'' : 2 < u^p * (1+ε) :=
      hp'.trans (mul_lt_mul_of_pos_left
        (hu'.trans_le (add_le_add le_rfl (min_le_left ..))) (pow_pos (zero_lt_one.trans hu) p))
    rw [he',div_le_iff₀ (by positivity),mul_comm (2:ℝ),← pow_succ] at hp
    rw [he',div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm (2:ℝ),
      ← pow_succ,mul_comm (_:ℝ) (1+ε)] at hp''
    exact ⟨k*p,m*p+1,hk',lt_of_le_of_ne hp (distinct hk' _),hp''⟩

/-- Choose the two alphabets so the multiplicative loss is as small as desired.
The integer gap between their sizes also controls the subtraction of one. -/
theorem alphabets {b : ℝ} (hb : 1 < b) :
    ∃ k m : ℕ, 0 < k ∧ (3:ℝ)^k < 2^m ∧ ((2:ℝ)^m / (3^k - 1)) * (2^m / 3^k) < b := by
  let ε := min ((b-1)/10) 1
  have he : 0 < ε := lt_min (by linarith) one_pos
  obtain ⟨k,m,hk,h₁,h₂⟩ := nearby he
  have hr : (1:ℝ) < 3^k := one_lt_pow₀ (by norm_num) hk.ne'
  have hg : (3:ℝ)^k+1 ≤ 2^m := by
    have ht : (3:ℕ)^k < 2^m := by exact_mod_cast h₁
    exact_mod_cast Nat.succ_le_of_lt ht
  have hq : (2:ℝ)^m / 3^k < 1+ε := (div_lt_iff₀ (by positivity)).mpr h₂
  have hp : (2:ℝ)^m / (3^k-1) < 1+4*ε := by
    apply (div_lt_iff₀ (by linarith : 0 < (3:ℝ)^k-1)).mpr
    have hr₃ : (3:ℝ) ≤ 3^k := le_self_pow₀ (by norm_num) hk.ne'
    nlinarith only [h₂,hg,mul_le_mul_of_nonneg_left hr₃ he.le]
  refine ⟨k,m,hk,h₁,?_⟩
  refine (mul_lt_mul_of_pos_right hp (by positivity : 0 < (2:ℝ)^m / 3^k)).trans
    ((mul_lt_mul_of_pos_left hq (by positivity)).trans ?_)
  nlinarith [show ε ≤ (b-1)/10 from min_le_left ..,show ε ≤ 1 from min_le_right ..]

end FirstBatch.III.Cover
