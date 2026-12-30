import FirstBatch.III.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # Symmetric beta posterior in section 6.2

The minimax proof uses Rolle's theorem in Binomial. Here we also verify
the posterior-mean explanation in the text, by integrating the derivative
of x^a (1−x)^b. The unnormalized density is used under both integrals. -/

noncomputable section
open MeasureTheory Set intervalIntegral
namespace FirstBatch.III.Prior

variable {a b : ℝ} {m : ℕ}

def density (a b x : ℝ) := x ^ (a-1) * (1-x) ^ (b-1)

private theorem first_half (ha : 0 < a) (b : ℝ) :
    IntervalIntegrable (density a b) volume 0 (1/2) := by
  apply IntervalIntegrable.mul_continuousOn
  · apply intervalIntegrable_rpow'
    linarith
  · apply ContinuousOn.rpow_const (continuous_const.sub continuous_id').continuousOn
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hx
    exact Or.inl (by linarith [hx.2])

theorem integrable (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (density a b) volume 0 1 := by
  refine (first_half ha b).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert ((first_half hb a).comp_add_right 1).symm using 1
  · funext x
    simp [density]
    ring_nf
  · norm_num
  · norm_num

theorem normalizer_pos (ha : 0 < a) (hb : 0 < b) :
    0 < ∫ x in (0:ℝ)..1, density a b x := by
  apply intervalIntegral_pos_of_pos_on (integrable ha hb) _ zero_lt_one
  intro x hx
  exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

private theorem derivative (a b : ℝ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => y^a * (1-y)^b)
      (a * density a b x - (a+b)*(density a b x*x)) x := by
  have hx' := sub_pos.mpr hx.2
  have hd := ((hasDerivAt_id' x).rpow_const (p := a) (Or.inl hx.1.ne')).mul
    (((hasDerivAt_id' x).const_sub 1).rpow_const (p := b) (Or.inl hx'.ne'))
  apply hd.congr_deriv
  simp only [density,Real.rpow_sub_one hx.1.ne',Real.rpow_sub_one hx'.ne']
  field_simp [hx.1.ne',hx'.ne']
  ring

theorem beta_mean (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, density a b x * x) / (∫ x in (0:ℝ)..1, density a b x) = a/(a+b) := by
  have hi := integrable ha hb
  have hj := hi.mul_continuousOn continuous_id'.continuousOn
  have ht := (hi.const_mul a).sub (hj.const_mul (a+b))
  have hc : Continuous (fun x : ℝ => x^a * (1-x)^b) :=
    (continuous_id'.rpow_const (fun _ => Or.inr ha.le)).mul
      ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr hb.le))
  have he := integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (derivative a b) ht
  rw [integral_sub (hi.const_mul a) (hj.const_mul (a+b)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    sub_self,Real.zero_rpow hb.ne',Real.zero_rpow ha.ne',mul_zero,zero_mul,sub_zero] at he
  rw [div_eq_div_iff (normalizer_pos ha hb).ne' (add_pos ha hb).ne']
  linarith only [he]

def alpha (m : ℕ) : ℝ := Real.sqrt m / 2
def postA (w : Word m) := alpha m + (ones w : ℝ)
def postB (w : Word m) := alpha m + ((m-ones w : ℕ) : ℝ)

/-- The likelihood updates the exponents by the two observed counts.
The statement on the open interval avoids irrelevant endpoint values
of a density with a possible integrable singularity. -/
theorem posterior (w : Word m) (t : Prob) (h₀ : 0 < t.val) (h₁ : t.val < 1) :
    density (alpha m) (alpha m) t.val * (bern t).iid m w =
      density (postA w) (postB w) t.val := by
  rw [bern_likelihood]
  unfold density postA postB
  rw [add_sub_right_comm,add_sub_right_comm (alpha m) (↑(m-ones w):ℝ) 1,
    Real.rpow_add h₀,Real.rpow_add (sub_pos.mpr h₁),Real.rpow_natCast,Real.rpow_natCast]
  ring

theorem posterior_mean (hm : m ≠ 0) (w : Word m) :
    (∫ x in (0:ℝ)..1, density (postA w) (postB w) x * x) /
      (∫ x in (0:ℝ)..1, density (postA w) (postB w) x) = shrink w := by
  have ha : 0 < alpha m := by unfold alpha; positivity
  have hp : 0 < postA w := by unfold postA; positivity
  have hq : 0 < postB w := by unfold postB; positivity
  rw [beta_mean hp hq,shrink,if_neg hm]
  unfold postA postB alpha
  rw [Nat.cast_sub (ones_le w)]
  congr 1 <;> ring

/-- Conditional squared-error optimality at every observed binary string. -/
theorem posterior_optimal (hm : m ≠ 0) (w : Word m) (z : ℝ) :
    (∫ x in (0:ℝ)..1, density (postA w) (postB w) x * (shrink w-x)^2) ≤
     ∫ x in (0:ℝ)..1, density (postA w) (postB w) x * (z-x)^2 := by
  have ha : 0 < alpha m := by unfold alpha; positivity
  have hp : 0 < postA w := by unfold postA; positivity
  have hq : 0 < postB w := by unfold postB; positivity
  let f := density (postA w) (postB w)
  have hi : IntervalIntegrable f volume 0 1 := integrable hp hq
  have hv : 0 < ∫ x in (0:ℝ)..1, f x := normalizer_pos hp hq
  have ht := (div_eq_iff hv.ne').mp (posterior_mean hm w)
  have hsq (u : ℝ) : IntervalIntegrable (fun x => f x * (u-x)^2) volume 0 1 :=
    hi.mul_continuousOn ((continuous_const.sub continuous_id').pow 2).continuousOn
  have he (x : ℝ) : f x * (z-x)^2 - f x * (shrink w-x)^2 =
      (z^2-(shrink w)^2) * f x - (2*(z-shrink w)) * (f x*x) := by ring
  rw [← sub_nonneg,← integral_sub (hsq z) (hsq (shrink w))]
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) ((hi.mul_continuousOn continuous_id'.continuousOn).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change (∫ x in (0:ℝ)..1, f x * x) = shrink w * (∫ x in (0:ℝ)..1, f x) at ht
  rw [ht]
  nlinarith only [mul_nonneg (sq_nonneg (z-shrink w)) hv.le]

end FirstBatch.III.Prior
