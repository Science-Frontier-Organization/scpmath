import FirstBatch.IV.WindowCharge

/-! # Cost of failures and high moments of the simultaneous charge -/

open MeasureTheory
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n k : ℕ} {hb : 0 < b}

private lemma absorb {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ≤ t * x^2 + t⁻¹ := by
  rcases le_total (x*t) 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ t * x^2))
    rw [← one_div]
    exact (le_div_iff₀ ht).mpr h
  · refine le_add_of_le_of_nonneg ?_ (inv_nonneg.mpr ht.le)
    nlinarith [mul_le_mul_of_nonneg_right h hx]

lemma charge_power_le (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ)
    (hk : 0 < k) (z) :
    charge hb A n R z ^ k ≤
      discount b R * (mass A b n z ^ k + mass A b n z ^ (2*k)) +
      (good hb A n R)ᶜ.indicator (fun _ => (discount b R)⁻¹) z := by
  have ht := discount_pos b R
  have hm := mass_nonneg A b n z
  by_cases hg : z ∈ good hb A n R
  · rw [Set.indicator_of_not_mem (show z ∉ (good hb A n R)ᶜ from fun h => h hg),add_zero,
      charge,mul_pow,mul_comm]
    have hw : weight hb A n R z ^ k ≤ discount b R := by
      have hv := pow_le_pow_of_le_one (weight_pos hb A n R z).le
        (weight_le hb A n R z) (show 1 ≤ k from hk)
      rw [pow_one] at hv
      exact hv.trans (by rw [weight,if_pos hg]; exact small_weight hb hg.1)
    exact mul_le_mul hw (le_add_of_nonneg_right (by positivity)) (by positivity) ht.le
  · rw [Set.indicator_of_mem hg,charge,weight,if_neg hg,mul_one,
      Nat.mul_comm 2 k,pow_mul]
    exact (absorb (pow_nonneg hm k) ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) ht.le) le_rfl)

def chargeUpper (b k n : ℕ) := massUpper b k n + massUpper b (2*k) n + 2*((n:ℝ)+1)

lemma charge_upper (b : ℕ) (hk : 0 < k) : Bound sizeScale (2*k) (chargeUpper b k) :=
  (((mass_upper b k).widen (by omega)).add (mass_upper b (2*k))).add
    ((size_succ_bound.left (by norm_num : (0:ℝ) ≤ 2)).widen (by omega))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Measure (Sample b × Ω)}

theorem charge_moment (p : Process P A volume) (hT : ExactCoupling b P T)
    (hb : 0 < b) (n : ℕ) (R : ℝ) (hk : 0 < k) :
    Integrable (fun z => charge hb A n R z ^ k) T ∧
    (∫ z, charge hb A n R z ^ k ∂T) ≤ discount b R * chargeUpper b k n := by
  letI := hT.1
  have h₁ := mass_moment p hT n k
  have h₂ := mass_moment p hT n (2*k)
  have hm : Integrable (fun z => charge hb A n R z ^ k) T := by
    refine h₁.1.mono' ((charge_measurable p hb n R).pow_const k).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (charge_nonneg _ _ _ _ _) _)]
    exact pow_le_pow_left₀ (charge_nonneg _ _ _ _ _) (charge_le _ _ _ _ _) k
  have ht := discount_pos b R
  have hp := failure_prob p hT hb n R
  rw [← discount_sq] at hp
  have hf : T.real (good hb A n R)ᶜ * (discount b R)⁻¹ ≤
      discount b R * (2*((n:ℝ)+1)) := by
    rw [← div_eq_mul_inv,div_le_iff₀ ht]
    exact hp.trans_eq (by ring)
  have he := (good_measurable p hb n R).compl
  have ia := (h₁.1.add h₂.1).const_mul (discount b R)
  have ib := (integrable_const (μ := T) (discount b R)⁻¹).indicator he
  refine ⟨hm,(integral_mono hm (ia.add ib) (charge_power_le hb A n R hk)).trans ?_⟩
  simp only [Pi.add_apply] at ia ⊢
  rw [integral_add ia ib,integral_const_mul,integral_add h₁.1 h₂.1,
    integral_indicator_const _ he,smul_eq_mul,chargeUpper,mul_add (discount b R) (massUpper b k n + _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) ht.le) hf

end
end FirstBatch.IV.Windows
