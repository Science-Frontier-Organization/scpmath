import FirstBatch.VI.Admissible

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Filter Topology

/-! Remark 6.6. The discrete formulation of a subpower scale
requires h(n)^d = o(n) for each fixed natural d. -/

def Subpower (h : ℕ → ℕ) :=
  ∀ d : ℕ, Tendsto (fun n => ((h n:ℝ)^d) / n) atTop (𝓝 0)

theorem polylog_subpower (p : ℕ) : Subpower (polylog p) := by
  intro d
  let k := p*d
  have small := (isLittleO_log_rpow_rpow_atTop (k:ℝ)
    (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp nat_top
  have e := (digit_ratio.pow k).mul small
  rw [mul_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have q := log_pos n hn
  simp only [Function.comp_apply,Real.rpow_one,Real.rpow_natCast,polylog,Nat.cast_pow,
    div_pow,←pow_mul,k]
  field_simp

variable {h : ℕ → ℕ}

theorem Subpower.invert (growth : Subpower h) (top : Tendsto h atTop atTop) (D E d : ℕ) :
    ∀ᶠ n in atTop, (D*h n+E+2)^d < n := by
  have t := (growth d).const_mul (((D+E+2:ℕ):ℝ)^d)
  rw [mul_zero] at t
  filter_upwards [top.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ),
    (tendsto_order.mp t).2 1 zero_lt_one] with n hn h0 ht
  have a : D*h n+E+2 ≤ (D+E+2)*h n := by
    rw [add_mul,add_mul]
    have := Nat.le_mul_of_pos_right E hn
    omega
  rw [←mul_div_assoc,div_lt_one (by exact_mod_cast h0 : (0:ℝ) < n),←mul_pow] at ht
  refine (Nat.pow_le_pow_left a d).trans_lt ?_
  exact_mod_cast ht

/-- Even if the target length is only required to fit up to constant
factors and a fixed additive error, every such padding has superpolynomial
output length. The conclusion is uniform over all choices of the padded n. -/
theorem superpolynomial_padding (growth : Subpower h) (top : Tendsto h atTop atTop)
    (D E d : ℕ) :
    ∀ᶠ m in atTop, ∀ n, m ≤ D*h n + E → (m+2)^d < n := by
  obtain ⟨N,u⟩ := eventually_atTop.mp (growth.invert top D E d)
  filter_upwards [eventually_gt_atTop (D*(∑ i ∈ Finset.range N, h i)+E)] with m hm
  intro n fit
  have e : N ≤ n := by
    apply Nat.le_of_not_lt
    intro bad
    have l : h n ≤ ∑ i ∈ Finset.range N, h i :=
      Finset.single_le_sum (f:=h) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr bad)
    exact hm.not_le (fit.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right fit _) _).trans_lt (u n e)

theorem no_log_padding (growth : Subpower h) (top : Tendsto h atTop atTop)
    {U : ℕ → ℕ} (u : LogMap U) (D E : ℕ) :
    ∀ᶠ m in atTop, D * h (U m) + E < m := by
  obtain ⟨d,v⟩ := u.poly
  filter_upwards [superpolynomial_padding growth top D E d] with m hm
  exact lt_of_not_ge (fun e => (hm (U m) e).not_le (v m))

#print axioms polylog_subpower
#print axioms superpolynomial_padding
#print axioms no_log_padding
end
end FirstBatch.VI
