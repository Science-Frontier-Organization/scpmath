import FirstBatch.IV.CLTGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourier tests for real and finite-dimensional Gaussian laws

A finite vector of real variables is identified by its dot products.
This avoids changing the measurable space on a function type to a
particular choice of Euclidean norm. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory ProbabilityTheory Finset Real Filter Topology Grid
noncomputable section

def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)
def damp (v : ℝ) : ℂ := Complex.exp (- (v:ℂ) / 2)

@[fun_prop] lemma wave_continuous : Continuous wave := by unfold wave; fun_prop
@[fun_prop] lemma damp_continuous : Continuous damp := by unfold damp; fun_prop

@[simp] lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma wave_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  rw [wave,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

lemma damp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    damp (∑ i ∈ s, f i) = ∏ i ∈ s, damp (f i) := by
  rw [damp,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_div,Complex.exp_sum]
  rfl

lemma char_normal {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    (∫ x, wave (x*t) ∂normal v) = damp (v*t^2) := by
  calc
    _ = charFun (normal v) t := by
      rw [charFun_apply_real]
      simp only [wave,Complex.ofReal_mul,mul_comm (t:ℂ)]
    _ = _ := by
      rw [normal,charFun_gaussianReal,damp,Real.coe_toNNReal _ hv,Complex.ofReal_zero,
        mul_zero,zero_mul,zero_sub,Complex.ofReal_mul,Complex.ofReal_pow,neg_div]

variable {ι : Type*} [Fintype ι]

lemma integral_pi_prod (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℂ) :
    (∫ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫ x, f i x ∂μ i :=
  @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℝ) f
    (fun i => MeasureSpace.mk (μ i)) (fun i => inferInstanceAs (SigmaFinite (μ i)))

lemma char_normal_pi (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (w : ι → ℝ) :
    (∫ x, wave (∑ i, x i * w i) ∂Measure.pi (fun i => normal (v i))) =
    damp (∑ i, v i * w i ^ 2) := by
  simp_rw [wave_sum]
  rw [integral_pi_prod (fun i => normal (v i)) (fun i x => wave (x * w i)),damp_sum]
  exact Finset.prod_congr rfl (fun i _ => char_normal (hv i) (w i))

def dot : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (LinearMap.proj i).smulRight (LinearMap.proj i)

lemma dot_apply (x w : ι → ℝ) : dot x w = ∑ i, x i * w i := by
  simp [dot,LinearMap.sum_apply]

lemma dot_separates (x : ι → ℝ) (hx : x ≠ 0) : dot x ≠ 0 := by
  classical
  intro hz
  apply hx
  funext j
  have h := LinearMap.congr_fun hz (fun i => if j = i then (1:ℝ) else 0)
  simpa [dot_apply] using h

lemma continuous_dot : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => dot p.1 p.2) := by
  simp_rw [dot_apply]
  fun_prop

lemma vector_ext {P Q : Measure (ι → ℝ)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ w : ι → ℝ,
      (∫ x, wave (∑ i, x i * w i) ∂P) = ∫ x, wave (∑ i, x i * w i) ∂Q) :
    P = Q := by
  refine ext_of_integral_char_eq (P := P) (P' := Q)
    (L := dot (ι := ι)) continuous_probChar probChar_ne_one
    (dot_separates (ι := ι)) (continuous_dot (ι := ι)) ?_
  intro w
  change (∫ x, (probChar (dot x w) : ℂ) ∂P) = ∫ x, (probChar (dot x w) : ℂ) ∂Q
  simp only [probChar_apply,dot_apply]
  exact h w

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

lemma normal_of_wave {v : ℝ} (hv : 0 ≤ v) {X : Ω → ℝ} (m : Measurable X)
    (h : ∀ t : ℝ, (∫ ω, wave (X ω * t) ∂Q) = damp (v*t^2)) :
    Q.map X = normal v := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,charFun_apply_real,integral_map m.aemeasurable
    (by apply Continuous.aestronglyMeasurable; fun_prop)]
  have he := (h t).trans (char_normal hv t).symm
  simpa only [wave,Complex.ofReal_mul,mul_comm (t:ℂ)] using he

lemma independent_of_wave {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {X : ι → Ω → ℝ}
    (m : ∀ i, Measurable (X i)) (law : ∀ i, Q.map (X i) = normal (v i))
    (h : ∀ w : ι → ℝ, (∫ ω, wave (∑ i, X i ω * w i) ∂Q) = damp (∑ i, v i * w i^2)) :
    iIndepFun X Q := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (m i).aemeasurable)]
  simp_rw [law]
  apply vector_ext
  intro w
  rw [integral_map (measurable_pi_lambda _ m).aemeasurable
      (by apply Continuous.aestronglyMeasurable; fun_prop),char_normal_pi _ hv]
  exact h w

end
end FirstBatch.IV.Wiener
