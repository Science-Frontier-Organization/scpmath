import FirstBatch.IV.AppendixWindowTrials
import FirstBatch.IV.PPPTriangle

/-! # Appendix C.1. The two half-window tests, with the constants in (C.4)–(C.6) -/

namespace FirstBatch.IV.Windows.Halves
open MeasureTheory Finset Poisson
open scoped ENNReal Classical
noncomputable section

variable {b i : ℕ} {a r h : ℝ}

lemma coin_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (ht : (b:ℝ)*x ≤ 1) :
    b*x/2 ≤ 1 - (1-x)^b := by
  have e : (1-x)^b ≤ Real.exp (-(b*x)) := by
    rw [← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
  have hx' : 0 ≤ (b:ℝ)*x := by positivity
  have f : Real.exp (-(b*x)) ≤ 1-b*x/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
    nlinarith [mul_nonneg hx' (sub_nonneg.mpr ht)]
  linarith

theorem equationC4 (ha : 4 ≤ a) (hr : 1 ≤ r) (hb : (b:ℝ) ≤ 4*r) (hi : i ∈ right a r) :
    (b:ℝ)/(8*r) ≤ 1 - (1 - 1/(4*r))^b ∧
    1 - (1 - 1/(4*r))^b ≤ (pointerLaw b).real (rowHit b (left a r) i) := by
  have hr' : 0 < r := by linarith
  have ht : b * (1/(4*r)) ≤ (1:ℝ) := by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr hb
  have hp := right_pos (by linarith : 0 < a) hr'.le hi
  have hs := fun j hj => before (j := j) hj hi
  have h := equationC3 ha hr hi
  have hu := hit_range hp hs
  rw [hit_rate b hp hs]
  refine ⟨?_,sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith) _) _⟩
  rw [show (b:ℝ)/(8*r) = b*(1/(4*r))/2 by ring]
  exact coin_bound (by positivity) (h.trans hu) ht

def successes (b : ℕ) (a r : ℝ) (ω : Sample b) : ℝ :=
  ∑ i ∈ right a r, (rowHit b (left a r) i).indicator (fun _ => (1:ℝ)) ω

lemma mass_bound (hb : 0 < b) (hh : 4 ≤ scale b h) (hr : 1 ≤ r) :
    h^2/32 ≤ (right (scale b h) r).card * ((b:ℝ)/(8*r)) := by
  have hr' : 0 < r := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (half_sizes hh hr'.le).2 (by positivity))
  unfold scale
  apply le_of_eq
  field_simp
  ring

theorem equationC5 (hb : 0 < b) (hh : 4*Real.sqrt b ≤ h) (hr : 1 ≤ r) (hbr : (b:ℝ) ≤ 4*r) :
    Integrable (successes b (scale b h) r) (pointerLaw b) ∧
    h^2/32 ≤ ∫ ω, successes b (scale b h) r ω ∂pointerLaw b := by
  have ha := scale_large hb hh
  have hm (i) : MeasurableSet (rowHit b (left (scale b h) r) i) :=
    (none_measurable ..).compl
  have hi (i) : Integrable ((rowHit b (left (scale b h) r) i).indicator (fun _ => (1:ℝ)))
      (pointerLaw b) := (integrable_const _).indicator (hm i)
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  unfold successes
  rw [integral_finset_sum _ fun i _ => hi i]
  refine (mass_bound hb ha hr).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i h
  rw [integral_indicator_const _ (hm i),smul_eq_mul,mul_one]
  exact le_trans (equationC4 ha hr hbr h).1 (equationC4 ha hr hbr h).2

theorem empty_probability (hb : 0 < b) (hh : 4*Real.sqrt b ≤ h) (hr : 1 ≤ r)
    (hbr : (b:ℝ) ≤ 4*r) :
    (pointerLaw b).real (noneHit b (left (scale b h) r) (right (scale b h) r))
      ≤ Real.exp (-(h^2/32)) := by
  have ha := scale_large hb hh
  have hp {i} (hi : i ∈ right (scale b h) r) : 0 < i :=
    right_pos (by linarith : 0 < scale b h) (by linarith) hi
  have hs (i) (hi : i ∈ right (scale b h) r) (j) (hj : j ∈ left (scale b h) r) : j < i :=
    before hj hi
  rw [none_rate b (fun _ hi => hp hi) hs]
  refine le_trans (b := ∏ _ ∈ right (scale b h) r, Real.exp (-(b/(8*r:ℝ)))) ?_ ?_
  · apply prod_le_prod
    · exact fun i hi => pow_nonneg (sub_nonneg.mpr (hit_range (hp hi) (hs i hi))) b
    intro i hi
    have hi' := le_trans (equationC4 ha hr hbr hi).1 (equationC4 ha hr hbr hi).2
    rw [hit_rate b (hp hi) (hs i hi)] at hi'
    linarith [Real.add_one_le_exp (-(b/(8*r:ℝ)))]
  · rw [prod_const,← Real.exp_nat_mul,mul_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (mass_bound hb ha hr))

theorem equationC6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {N : ℕ} (p : Process P A volume) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hN : (r+1)*h < N) :
    P.real {ω | ¬ avoids (A N ω) (wedge (r*h) ((r+1)*h))} = 1 - Real.exp (-(h^2/2)) := by
  have hs := wedge_subset (mul_nonneg hr hh) hN
  have he := p.measurable N _ (wedge_measurable ..) hs
  change P.real {ω | avoids (A N ω) (wedge (r*h) ((r+1)*h))}ᶜ = _
  rw [measureReal_compl he,measureReal_def,measure_univ,ENNReal.toReal_one,measureReal_def,
    p.void N _ (wedge_measurable ..) hs,wedge_area (by linarith),
    show (r+1)*h-r*h=h by ring,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

#print axioms equationC1
#print axioms equationC2
#print axioms equationC3
#print axioms equationC4
#print axioms equationC5
#print axioms empty_probability
#print axioms equationC6
end
end FirstBatch.IV.Windows.Halves
