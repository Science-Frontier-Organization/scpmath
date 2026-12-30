import FirstBatch.IV.AppendixColorAverage

/-! # Appendix C.3. The exact factor two, for all real p ≥ 1 -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
noncomputable section

variable {ι κ : Type*} [Fintype κ] {p : ℝ}

def pairs (S : κ → Finset (Label ι)) := ∑ i, ((S i).card.choose 2:ℝ)
def cross (S : κ → Finset (Label ι)) (x : Marks ι) := ∑ i, redBlue (S i) x

lemma mean (S : κ → Finset (Label ι)) :
    Integrable (cross S) (marks ι) ∧
    (∫ x, cross S x ∂marks ι) = pairs S / 2 := by
  have hi (i) := (rb_mean (S i)).1
  refine ⟨integrable_finset_sum _ fun i _ => hi i,?_⟩
  unfold cross
  rw [integral_finset_sum _ fun i _ => hi i,pairs,sum_div]
  exact sum_congr rfl fun i _ => (rb_mean _).2

lemma conditional (S : κ → Finset (Label ι)) (hp : 1 ≤ p) :
    ‖pairs S‖ₑ ^ p ≤ ∫⁻ x, ‖(2:ℝ)*cross S x‖ₑ ^ p ∂marks ι := by
  have hp' := zero_lt_one.trans_le hp
  let f := fun x => (2:ℝ) * cross S x
  have hfi : Integrable f (marks ι) := (mean S).1.const_mul _
  have hfs (x) : 0 ≤ f x := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => rb_nonneg ..)
  have hfe : (∫ x, f x ∂marks ι) = pairs S := by
    rw [show f = fun x => (2:ℝ) * cross S x from rfl,integral_const_mul,(mean S).2]
    ring
  have hfu (x) : f x ≤ (2:ℝ) * ∑ i, ((S i).card:ℝ)^2 :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => rb_le ..) (by norm_num)
  have hi : Integrable (fun x => (f x)^p) (marks ι) := by
    apply (integrable_const (((2:ℝ) * ∑ i, ((S i).card:ℝ)^2)^p)).mono'
      ((hfi.aemeasurable.pow_const p).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfs x) _)]
      exact Real.rpow_le_rpow (hfs x) (hfu x) hp'.le
  have hc : Continuous (fun t : ℝ => t^p) := continuous_id.rpow_const fun _ => Or.inr hp'.le
  have hj := (convexOn_rpow hp).map_integral_le hc.continuousOn isClosed_Ici
    (ae_of_all _ hfs) hfi hi
  rw [hfe] at hj
  have hn : 0 ≤ pairs S := by unfold pairs; positivity
  rw [Real.enorm_eq_ofReal hn,ENNReal.ofReal_rpow_of_nonneg hn hp'.le]
  refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Real.rpow_nonneg (hfs x) _)]
  exact lintegral_congr fun x => by
    change ENNReal.ofReal (f x ^ p) = ‖f x‖ₑ ^ p
    rw [Real.enorm_eq_ofReal (hfs x),ENNReal.ofReal_rpow_of_nonneg (hfs x) hp'.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem norm_le (S : Ω → κ → Finset (Label ι)) {G : Ω × Marks ι → ℝ}
    (mG : Measurable G) (e : ∀ ω x, G (ω,x) = cross (S ω) x) (hp : 1 ≤ p) :
    eLpNorm (fun ω => pairs (S ω)) (ENNReal.ofReal p) P ≤
      2 * eLpNorm G (ENNReal.ofReal p) (P.prod (marks ι)) := by
  have hp' := zero_lt_one.trans_le hp
  have h₀ := (ENNReal.ofReal_pos.mpr hp').ne'
  rw [show (2:ℝ≥0∞) = ‖(2:ℝ)‖ₑ by norm_num [Real.enorm_eq_ofReal],
    ← eLpNorm_const_smul,eLpNorm_eq_lintegral_rpow_enorm h₀ ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm h₀ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp'.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have hm : Measurable (fun w => ‖((2:ℝ) • G) w‖ₑ ^ p) :=
    (mG.const_smul (2:ℝ)).enorm.pow_const p
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_mono
  intro ω
  simp only [Pi.smul_apply,smul_eq_mul,e]
  exact conditional _ hp

end
end FirstBatch.IV.Poisson.ItemColor
