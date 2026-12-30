import FirstBatch.IV.WienerChar
import Mathlib.Probability.ProductMeasure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Independent standard normals and their finite linear combinations

All refinements live on one countable product of probability spaces.
Finite coefficient vectors keep both the algebraic refinement identities
and the covariance calculations independent of almost-everywhere choices. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory ProbabilityTheory Finset Real Filter Topology Grid
noncomputable section

abbrev Index := ℕ × ℕ
abbrev Vec := Index →₀ ℝ
abbrev Sample := Index → ℝ

def law : Measure Sample := Measure.infinitePi (fun _ : Index => normal 1)

instance law_prob : IsProbabilityMeasure law := by unfold law; infer_instance

def noise (ω : Sample) : Vec →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ ω

def cov : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.lapply i)

lemma noise_eq (ω : Sample) (x : Vec) :
    noise ω x = ∑ i ∈ x.support, x i * ω i := by
  simp only [noise,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]

@[fun_prop] lemma measurable_noise (x : Vec) : Measurable fun ω => noise ω x := by
  simp_rw [noise_eq]
  fun_prop

lemma cov_eq (x y : Vec) :
    cov x y = ∑ i ∈ x.support, x i * y i := by
  simp only [cov,Finsupp.linearCombination_apply,Finsupp.sum,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finsupp.lapply_apply]

lemma cov_self_nonneg (x : Vec) : 0 ≤ cov x x := by
  rw [cov_eq]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

@[simp] lemma cov_single_left (i : Index) (c : ℝ) (y : Vec) :
    cov (Finsupp.single i c) y = c * y i := by
  simp only [cov,Finsupp.linearCombination_single,LinearMap.smul_apply,smul_eq_mul,
    Finsupp.lapply_apply]

@[simp] lemma cov_single_right (i : Index) (c : ℝ) (x : Vec) :
    cov x (Finsupp.single i c) = x i * c := by
  rw [cov_eq]
  by_cases hi : i ∈ x.support
  · simp [Finsupp.single_apply,hi]
  · simp [Finsupp.single_apply,hi,Finsupp.not_mem_support_iff.mp hi]

lemma cov_symm (x y : Vec) : cov x y = cov y x := by
  rw [cov_eq,cov_eq]
  have he (z w : Vec) (s : Finset Index) (h : z.support ⊆ s) :
      (∑ i ∈ z.support, z i * w i) = ∑ i ∈ s, z i * w i :=
    Finset.sum_subset h fun _ _ hi => by rw [Finsupp.not_mem_support_iff.mp hi,zero_mul]
  rw [he x y _ (subset_union_left (s₂ := y.support)),
    he y x _ (subset_union_right (s₁ := x.support))]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma noise_fourier (x : Vec) :
    (∫ ω, wave (noise ω x) ∂law) = damp (cov x x) := by
  let s := x.support
  let f : (s → ℝ) → ℂ := fun a => wave (∑ i : s, a i * x i)
  have hf : Continuous f := by unfold f; fun_prop
  have he (ω : Sample) : wave (noise ω x) = f (s.restrict ω) := by
    rw [noise_eq,Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    unfold f
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  simp_rw [he]
  rw [law,integral_restrict_infinitePi _ hf.aestronglyMeasurable]
  have h := char_normal_pi (fun _ : s => (1:ℝ)) (fun _ => zero_le_one) (fun i => x i)
  rw [cov_eq,Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  simpa only [one_mul,sq] using h

lemma noise_distribution (x : Vec) :
    law.map (fun ω => noise ω x) = normal (cov x x) := by
  apply normal_of_wave (cov_self_nonneg x) (measurable_noise x)
  intro t
  have h := noise_fourier (t • x)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  rw [show cov x x * t^2 = t * (t * cov x x) by ring]
  simpa only [mul_comm t (noise _ _)] using h

end
end FirstBatch.IV.Wiener
