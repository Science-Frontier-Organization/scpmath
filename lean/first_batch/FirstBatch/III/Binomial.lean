import FirstBatch.III.Samples
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The binomial equalizer and a lower bound via Rolle's theorem

Instead of invoking a packaged Bayes or minimax result, differentiate the finite
likelihood sum multiplied by the symmetric beta weight. It vanishes at both
ends. At a stationary point the linear term in the risk difference cancels. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {m : ℕ}

def ones (w : Word m) := (univ.filter fun i => w i = 1).card

theorem ones_le (w : Word m) : ones w ≤ m := by
  simpa [ones] using card_le_univ (univ.filter fun i => w i = 1)

@[simp] theorem ones_prepend (b : Bit) (w : Word m) :
    ones (prepend b w) = (if b = 1 then 1 else 0) + ones w := by
  simp only [ones, card_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem bern_likelihood (t : Prob) (w : Word m) :
    (bern t).iid m w = t.val ^ ones w * (1-t.val) ^ (m-ones w) := by
  have he (i) : bern t (w i) = if w i = 1 then t.val else 1-t.val := by
    rcases bit_cases (w i) with h | h <;> simp [h]
  rw [Law.iid_apply]
  simp only [he]
  rw [prod_ite, prod_const, prod_const]
  have hc := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => w i = 1)
  rw [card_univ, Fintype.card_fin] at hc
  unfold ones
  congr 2
  omega

/-- A shifted second moment. Taking the shift zero gives the variance. -/
theorem bern_moment (t : Prob) (m : ℕ) (z : ℝ) :
    ((bern t).iid m).mean (fun w => ((ones w : ℝ) - m * t.val + z)^2) =
      m * t.val * (1 - t.val) + z^2 := by
  induction m generalizing z with
  | zero =>
    rw [Law.iid_zero]
    simp [ones]
  | succ m ih =>
    rw [Law.iid_succ, mean_bern]
    have hf (b : Bit) : ((bern t).iid m).mean (fun w =>
        ((ones (prepend b w) : ℝ) - (m+1 : ℕ) * t.val + z)^2) =
        m * t.val * (1-t.val) + (z + (if b = 1 then 1 else 0) - t.val)^2 := by
      rw [← ih]
      apply Law.mean_congr
      intro w _
      rw [ones_prepend]
      split_ifs <;> push_cast <;> ring
    unfold prepend at hf
    rw [hf, hf]
    simp only [zero_ne_one, ↓reduceIte, Nat.cast_succ]
    ring

/-- The midpoint for no data and the classical binomial shrinkage rule otherwise. -/
def shrink (w : Word m) : ℝ := if m = 0 then 1/2 else
  ((ones w : ℝ) + Real.sqrt m / 2) / (m + Real.sqrt m)

theorem shrink_mem (w : Word m) : shrink w ∈ Set.Icc (0:ℝ) 1 := by
  unfold shrink
  split
  next => exact ⟨by norm_num, by norm_num⟩
  next hm =>
    have hp : (0:ℝ) < m + Real.sqrt m := by positivity
    refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
    have ho : (ones w : ℝ) ≤ m := by exact_mod_cast ones_le w
    linarith [Real.sqrt_nonneg (m:ℝ)]

theorem shrink_risk (t : Prob) (hm : m ≠ 0) :
    ((bern t).iid m).mean (fun w => (shrink w - t.val)^2) =
      1 / (4 * (1+Real.sqrt m)^2) := by
  let s := Real.sqrt m
  have hs : 0 < s := by unfold s; positivity
  have hs' : s^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : 0 < (m : ℝ) + s := by positivity
  have he (w : Word m) :
      (shrink w - t.val)^2 = ((m:ℝ) + s)⁻¹ ^ 2 *
        ((ones w : ℝ) - m * t.val + s*(1/2-t.val))^2 := by
    rw [shrink, if_neg hm]
    change (((ones w : ℝ) + s/2) / ((m:ℝ)+s) - t.val)^2 = _
    field_simp
    ring
  simp only [he]
  rw [Law.mean_mul, bern_moment]
  change _ = 1 / (4*(1+s)^2)
  rw [← hs']
  field_simp
  ring

private def weight (w : Word m) (x : ℝ) :=
  x ^ (Real.sqrt m / 2 + (ones w : ℝ)) *
    (1-x) ^ (Real.sqrt m / 2 + ((m-ones w : ℕ) : ℝ))

private def factor (m : ℕ) (x : ℝ) :=
  ((m:ℝ) + Real.sqrt m) * x ^ (Real.sqrt m / 2) * (1-x) ^ (Real.sqrt m / 2) / (x*(1-x))

private theorem weight_deriv (hm : m ≠ 0) (w : Word m) (t : Prob)
    (ht : 0 < t.val) (ht' : t.val < 1) :
    HasDerivAt (weight w) (factor m t.val * ((bern t).iid m w * (shrink w - t.val))) t.val := by
  let a := Real.sqrt m / 2
  let b := (ones w : ℝ)
  let k := ((m-ones w : ℕ) : ℝ)
  have hk : k = (m : ℝ) - b := Nat.cast_sub (ones_le w)
  have hv := sub_pos.mpr ht'
  have hd := ((hasDerivAt_id' t.val).rpow_const (p := a+b) (Or.inl ht.ne')).mul
    (((hasDerivAt_id' t.val).const_sub 1).rpow_const (p := a+k) (Or.inl hv.ne'))
  apply hd.congr_deriv
  simp only [Real.rpow_sub_one ht.ne', Real.rpow_sub_one hv.ne',
    Real.rpow_add ht a b, Real.rpow_add hv a k]
  rw [bern_likelihood, shrink, if_neg hm]
  have he : t.val ^ b = t.val ^ ones w := Real.rpow_natCast _ _
  have he' : (1-t.val) ^ k = (1-t.val) ^ (m-ones w) := Real.rpow_natCast _ _
  rw [he, he', hk]
  unfold a b factor
  have hp : (0:ℝ) < m + Real.sqrt m := by positivity
  field_simp
  ring

/-- This identity holds for every real-valued perturbation of the rule, including
the conditional mean displacement of an arbitrary randomized estimator. -/
theorem zero_cross_term (e : Word m → ℝ) :
    ∃ t : Prob, ((bern t).iid m).mean (fun w => (shrink w - t.val) * e w) = 0 := by
  by_cases hm : m = 0
  · subst m
    refine ⟨⟨1/2,by norm_num,by norm_num⟩,?_⟩
    simp [shrink, Law.mean]
  have hs : 0 < Real.sqrt m / 2 := by positivity
  let f := fun x : ℝ => ∑ w : Word m, weight w x * e w
  have hc : Continuous f := by
    apply continuous_finset_sum
    intro w _
    unfold weight
    exact ((continuous_id'.rpow_const (fun _ => Or.inr (by positivity))).mul
      ((continuous_const.sub continuous_id').rpow_const
        (fun _ => Or.inr (by positivity)))).mul continuous_const
  have he : f 0 = f 1 := by
    have hl (w : Word m) : weight w 0 = 0 := by
      unfold weight
      rw [Real.zero_rpow (by positivity), zero_mul]
    have hr (w : Word m) : weight w 1 = 0 := by
      unfold weight
      rw [sub_self, Real.zero_rpow (by positivity), mul_zero]
    simp [f,hl,hr]
  obtain ⟨x,hx,hz⟩ := exists_deriv_eq_zero (show (0:ℝ) < 1 by norm_num) hc.continuousOn he
  let t : Prob := ⟨x,hx.1.le,hx.2.le⟩
  refine ⟨t, ?_⟩
  have hd : HasDerivAt f
      (factor m x * ((bern t).iid m).mean (fun w => (shrink w - t.val) * e w)) x := by
    rw [Law.mean, mul_sum]
    unfold f
    apply HasDerivAt.sum
    intro w _
    apply ((weight_deriv hm w t hx.1 hx.2).mul_const (e w)).congr_deriv
    change factor m x * ((bern t).iid m w * (shrink w - t.val)) * e w = _
    ring
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hp : 0 < factor m x := by unfold factor; positivity
  exact (mul_eq_zero.mp (hd.deriv.symm.trans hz)).resolve_left hp.ne'

end FirstBatch.III
