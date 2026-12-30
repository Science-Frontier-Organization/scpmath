import FirstBatch.IV.PPPTally
import FirstBatch.IV.PPPGenerating
import Mathlib.MeasureTheory.Integral.Prod

/-! # Multiplicative tests on the cloud

For a measurable function valued in the closed complex unit disk, compute
the expectation of its product over every point in the window. Conditioning
on a layer size gives a finite product, then the Poisson generating function
evaluates the remaining average. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

variable (S : Source) {f : Plane → ℂ}

def rowTest (f : Plane → ℂ) (r : Row) := ∏ k ∈ range r.1, f (r.2 k)

lemma measurable_rowTest (mf : Measurable f) : Measurable (rowTest f) :=
  measurable_choice measurable_fst
    (fun n (r : Row) => ∏ k ∈ range n, f (r.2 k))
    (fun _ => Finset.measurable_prod _ (fun i _ =>
      mf.comp ((measurable_pi_apply i).comp measurable_snd)))

lemma rowTest_bound (hf : ∀ p, ‖f p‖ ≤ 1) (r : Row) : ‖rowTest f r‖ ≤ 1 := by
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf _)

lemma stream_mean (mf : Measurable f) (n k : ℕ) :
    (∫ y, rowTest f (k,y) ∂stream S n) = (∫ p, f p ∂location S n)^k := by
  have h := product_mean (fun _ : ℕ => location S n) (range k) (fun _ => f) (fun _ => mf)
  simpa only [stream,rowTest,Finset.prod_const,Finset.card_range] using h

lemma row_mean (mf : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1) (n : ℕ) :
    (∫ r, rowTest f r ∂rowLaw S n) =
      Complex.exp ((rate S n:ℂ)*((∫ p, f p ∂location S n)-1)) := by
  have h : Integrable (rowTest f) (rowLaw S n) :=
    integrable_bounded (measurable_rowTest mf) (rowTest_bound hf)
  have ha : ‖∫ p, f p ∂location S n‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := location S n) (f := f) (ae_of_all _ hf)
  rw [rowLaw,integral_prod _ h]
  simp_rw [stream_mean S mf]
  exact poisson_pgf _ ha

lemma cloud_test_regular {ω : Sample} (h : regular ω) (N : ℕ) (f : Plane → ℂ) :
    (∏ p ∈ cloud N ω, f p) = ∏ n ∈ range N, rowTest f (ω n) := by
  rw [cloud,if_pos h,Finset.prod_image (fun _ _ _ _ he => mark_injective h he),
    labels,Finset.prod_biUnion (labels_disjoint N ω)]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [rowLabels,Finset.prod_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  rfl

lemma cloud_test (mf : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1) (N : ℕ) :
    (∫ ω, ∏ p ∈ cloud N ω, f p ∂sampleLaw S) =
      Complex.exp (∑ n ∈ range N, (rate S n:ℂ)*((∫ p, f p ∂location S n)-1)) := by
  calc
    _ = ∫ ω, ∏ n ∈ range N, rowTest f (ω n) ∂sampleLaw S := by
      refine integral_congr_ae ?_
      filter_upwards [regular_ae S] with ω h
      exact cloud_test_regular h N f
    _ = _ := by
      rw [sampleLaw,product_mean (rowLaw S) _ (fun _ => rowTest f)
        (fun _ => measurable_rowTest mf),Complex.exp_sum]
      exact Finset.prod_congr rfl fun n _ => row_mean S mf hf n

lemma indicator_mean (μ : Measure Plane) [IsProbabilityMeasure μ]
    {D : Set Plane} (mD : MeasurableSet D) (z : ℂ) :
    (∫ p, z ^ hit D p ∂μ) = 1 + (μ.real D:ℂ)*(z-1) := by
  have he (p : Plane) : z ^ hit D p = 1 + D.indicator (fun _ => z-1) p := by
    by_cases h : p ∈ D
    · simp [hit,h]
    · simp [hit,h]
  simp_rw [he]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mD),
    integral_indicator_const _ mD,Complex.real_smul]
  simp

lemma shell_indicator_mean (n : ℕ) {D : Set Plane} (mD : MeasurableSet D) (z : ℂ) :
    (rate S n:ℂ)*((∫ p, z ^ hit D p ∂location S n)-1) =
      (S.μ.real (D ∩ shell n):ℂ)*(z-1) := by
  rw [indicator_mean _ mD,add_sub_cancel_left,← mul_assoc,← rate_location S n D,Complex.ofReal_mul]

lemma count_pgf {D : Set Plane} (mD : MeasurableSet D) {N : ℕ} (hD : D ⊆ triangle N)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ ω, z^countIn D (cloud N ω) ∂sampleLaw S) =
      Complex.exp ((S.μ.real D:ℂ)*(z-1)) := by
  have mf : Measurable (fun p => z ^ hit D p) :=
    (measurable_of_countable (fun n : ℕ => z^n)).comp (measurable_hit mD)
  have he (C : Cloud) : z ^ countIn D C = ∏ p ∈ C, z ^ hit D p := by
    rw [countIn,Finset.card_filter,Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [he]
  rw [cloud_test S mf (fun _ => norm_pow_one hz _) N]
  simp_rw [shell_indicator_mean S _ mD z]
  rw [← Finset.sum_mul,← Complex.ofReal_sum,shell_sum S N D mD,Set.inter_eq_left.mpr hD]

end
end FirstBatch.IV.Poisson.PPP
