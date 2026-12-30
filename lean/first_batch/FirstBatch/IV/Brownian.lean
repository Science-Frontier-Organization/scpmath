import FirstBatch.IV.TimeChange
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Independence.Basic

/-! # Brownian normalization and Gaussian moments

The driving process is specified by measurable coordinates, continuous
sample paths, zero initial value, Gaussian increments and independence on
finite families of disjoint time intervals. These are properties of the
limit object, separate from any assertion about convergence of the adder.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal

namespace FirstBatch.IV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  {B : Ω → Trajectory} {T : ℝ}

structure StandardBrownian (Q : Measure Ω) (B : Ω → Trajectory) (T : ℝ) : Prop where
  start : ∀ᵐ ω ∂Q, B ω 0 = 0
  paths : ∀ᵐ ω ∂Q, ContinuousOn (B ω) (Set.Icc 0 T)
  coord : ∀ t ∈ Set.Icc 0 T, Measurable (fun ω => B ω t)
  increments : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    Q.map (fun ω => B ω t - B ω s) = gaussianReal 0 (t-s).toNNReal
  independent : ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ T) →
    (∀ i j, i ≠ j → v i ≤ u j ∨ v j ≤ u i) →
    iIndepFun (fun i ω => B ω (v i) - B ω (u i)) Q

lemma StandardBrownian.marginal (h : StandardBrownian Q B T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Q.map (fun ω => B ω t) = gaussianReal 0 t.toNNReal := by
  have hi := h.increments 0 t le_rfl ht.1 ht.2
  rw [sub_zero] at hi
  refine (Measure.map_congr ?_).trans hi
  filter_upwards [h.start] with ω hω
  rw [hω,sub_zero]

lemma scale_centered_gaussian {X : Ω → ℝ} {v : ℝ≥0}
    (h : Q.map X = gaussianReal 0 v) (c : ℝ) :
    Q.map (fun ω => c * X ω) =
      gaussianReal 0 ((c^2).toNNReal * v) := by
  have hx : AEMeasurable X Q := aemeasurable_of_map_neZero (by rw [h]; infer_instance)
  change Q.map ((fun x => c*x) ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.const_mul c).aemeasurable hx,
    h, gaussianReal_map_const_mul, mul_zero]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg c)).symm

lemma StandardBrownian.double (h : StandardBrownian Q B 1) :
    StandardBrownian Q (fun ω => doubleLimit (B ω)) 2 := by
  have he (s : ℝ) (hs : s ∈ Set.Icc 0 2) : s/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  constructor
  · filter_upwards [h.start] with ω hω
    simp [doubleLimit,hω]
  · exact h.paths.mono fun _ hω => doubleLimit_continuous hω
  · intro t ht
    exact (h.coord _ (he t ht)).const_mul _
  · intro s t hs hst ht
    have hi := h.increments (s/2) (t/2) (by linarith) (by linarith) (by linarith)
    simp only [doubleLimit, ← mul_sub]
    rw [scale_centered_gaussian hi]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ (by linarith)]
    change (Real.sqrt 2)^2 * (t/2 - s/2) = t-s
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · intro d u v hu hv
    have hi := h.independent d (fun i => u i / 2) (fun i => v i / 2)
      (by
        intro i
        obtain ⟨h₁,h₂,h₃⟩ := hu i
        exact ⟨by linarith, by linarith, by linarith⟩)
      (by
        intro i j hij
        rcases hv i j hij with h'|h'
        · left; linarith
        · right; linarith)
    simp only [doubleLimit, ← mul_sub]
    exact hi.comp (fun _ x => Real.sqrt 2 * x)
      (fun _ => measurable_id'.const_mul _)

lemma StandardBrownian.inverse_marginal (h : StandardBrownian Q B T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Q.map (fun ω => inverseLimit (B ω) t) = gaussianReal 0 (t^3).toNNReal := by
  simp only [inverseLimit]
  rw [scale_centered_gaussian (h.marginal ht)]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ (pow_nonneg ht.1 _)]
  ring

lemma StandardBrownian.one (h : StandardBrownian Q B 1) :
    Q.map (fun ω => B ω 1) = gaussianReal 0 1 := by
  simpa using h.marginal (t := 1) (by simp)

lemma StandardBrownian.inverse_one (h : StandardBrownian Q B 1) :
    Q.map (fun ω => inverseLimit (doubleLimit (B ω)) 1) = gaussianReal 0 1 := by
  simpa using h.double.inverse_marginal (t := 1) (by simp)

lemma StandardBrownian.measurable_inverse_one (h : StandardBrownian Q B 1) :
    Measurable (fun ω => inverseLimit (doubleLimit (B ω)) 1) :=
  (h.double.coord 1 (by simp)).const_mul _

variable [IsProbabilityMeasure Q]

/-- First two Gaussian moments, computed from the mathlib Gaussian mgf. -/
theorem gaussian_first_second {X : Ω → ℝ} {v : ℝ≥0}
    (h : Q.map X = gaussianReal 0 v) :
    (∫ ω, X ω ∂Q) = 0 ∧ (∫ ω, X ω ^ 2 ∂Q) = v := by
  have hm : mgf X Q = fun t => Real.exp ((v:ℝ) * t^2 / 2) := by
    ext t
    rw [mgf_gaussianReal h, zero_mul, zero_add]
  have he : integrableExpSet X Q = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    rw [hm]
    exact Real.exp_pos _
  have h₀ : (0:ℝ) ∈ interior (integrableExpSet X Q) := by simp [he]
  have hd (t : ℝ) :
      HasDerivAt (mgf X Q) (Real.exp ((v:ℝ)*t^2/2) * ((v:ℝ)*t)) t := by
    rw [hm]
    convert ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2).exp using 1
    ring
  have hd' : deriv (mgf X Q) = fun t => Real.exp ((v:ℝ)*t^2/2) * ((v:ℝ)*t) :=
    funext fun t => (hd t).deriv
  constructor
  · rw [← deriv_mgf_zero h₀, hd']
    simp
  · have h₂ := iteratedDeriv_mgf_zero h₀ 2
    rw [show 2 = Nat.succ 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd'] at h₂
    have hz := (hd 0).mul ((hasDerivAt_id' (0:ℝ)).const_mul (v:ℝ))
    rw [hm] at hz
    rw [hz.deriv] at h₂
    simpa using h₂.symm

end
end FirstBatch.IV
