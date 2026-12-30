import FirstBatch.IV.GridPath
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod

/-! # IV §4.1. Gaussian laws for replacing independent blocks -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


def normal (t : ℝ) := gaussianReal 0 t.toNNReal

instance (t : ℝ) : IsProbabilityMeasure (normal t) := by unfold normal; infer_instance

lemma normal_zero : normal 0 = Measure.dirac 0 := by simp [normal,gaussianReal_zero_var]

lemma normal_scale {t : ℝ} (ht : 0 ≤ t) :
    (normal 1).map (fun x => Real.sqrt t * x) = normal t := by
  unfold normal
  rw [gaussianReal_map_const_mul,mul_zero,Real.toNNReal_one,mul_one]
  congr 1
  exact NNReal.eq ((Real.sq_sqrt ht).trans (Real.coe_toNNReal _ ht).symm)

lemma normal_integral {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂normal t) = ∫ x, f (Real.sqrt t * x) ∂normal 1 := by
  rw [← normal_scale ht]
  exact integral_map (measurable_id'.const_mul _).aemeasurable hf.aestronglyMeasurable

lemma normal_moments {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, x ∂normal t) = 0 ∧ (∫ x, x^2 ∂normal t) = t := by
  have h : (normal t).map id = gaussianReal 0 t.toNNReal := Measure.map_id
  exact ⟨(gaussian_first_second h).1,(gaussian_first_second h).2.trans (Real.coe_toNNReal _ ht)⟩

lemma normal_mgf (t : ℝ) : (0:ℝ) ∈ interior (integrableExpSet id (normal t)) := by
  have h : (normal t).map id = gaussianReal 0 t.toNNReal := Measure.map_id
  have he : integrableExpSet id (normal t) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal h]
    exact Real.exp_pos _
  simp [he]

lemma normal_integrable_pow (t : ℝ) (n : ℕ) : Integrable (fun x => x^n) (normal t) :=
  integrable_pow_of_mem_interior_integrableExpSet (normal_mgf t) n

lemma normal_integrable_abs_pow (t : ℝ) (n : ℕ) : Integrable (fun x => |x|^n) (normal t) :=
  integrable_pow_abs_of_mem_interior_integrableExpSet (normal_mgf t) n

def normalThird := ∫ x, |x|^3 ∂normal 1

lemma normalThird_nonneg : 0 ≤ normalThird := integral_nonneg fun _ => by positivity

lemma normal_third {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, |x|^3 ∂normal t) = Real.sqrt t ^ 3 * normalThird := by
  rw [normal_integral ht (fun x => |x|^3) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg t),mul_pow,integral_const_mul,normalThird]

/-- Gaussian convolution including degenerate blocks, by uniqueness of characteristic functions. -/
lemma normal_sum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((normal s).prod (normal t)).map (fun z => z.1 + z.2) = normal (s+t) := by
  apply Measure.ext_of_charFun
  funext u
  have h : charFun (((normal s).prod (normal t)).map (fun z => z.1 + z.2)) u =
      charFun (normal s) u * charFun (normal t) u := by
    rw [charFun_apply_real,charFun_apply_real,charFun_apply_real,
      integral_map (measurable_fst.add measurable_snd).aemeasurable
        (by apply Continuous.aestronglyMeasurable; fun_prop), ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  rw [h]
  simp only [normal,charFun_gaussianReal,Real.toNNReal_add hs ht,NNReal.coe_add,
    Complex.ofReal_add,Complex.ofReal_zero,← Complex.exp_add]
  congr 1
  ring

lemma normal_convolution {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : ℝ → ℝ)
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, ∫ y, f (x+y) ∂normal t ∂normal s) = ∫ x, f x ∂normal (s+t) := by
  have hi : Integrable (fun z : ℝ × ℝ => f (z.1+z.2)) ((normal s).prod (normal t)) :=
    (integrable_const C).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hb _)
  rw [← normal_sum hs ht,integral_map (measurable_fst.add measurable_snd).aemeasurable
    hf.aestronglyMeasurable]
  exact (integral_prod _ hi).symm

lemma normal_continuity {v : ℕ → ℝ} {t : ℝ} (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t)
    (h : Tendsto v atTop (𝓝 t)) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂normal (v i)) atTop (𝓝 (∫ x, f x ∂normal t)) := by
  simp_rw [fun i => normal_integral (hv i) f hf,normal_integral ht f hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun _ => by apply Continuous.aestronglyMeasurable; fun_prop) (integrable_const C) ?_ ?_
  · exact fun i => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _
  · exact ae_of_all _ fun x => (hf.tendsto _).comp (h.sqrt.mul_const x)

end
end FirstBatch.IV.Grid
