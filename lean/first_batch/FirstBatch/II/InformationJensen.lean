import FirstBatch.II.InformationMutual
import Mathlib.Analysis.Convex.Integral

/-! # Averaging over the public seed, including the endpoint ε = 0 -/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → Channel k b}

variable {ε : ℝ} {d : Ω → Decoder k b}

/-- Accuracy is imposed separately on each input and each query. -/
def Accurate (P : Measure Ω) (a : Ω → Channel k b) (d : Ω → Decoder k b) (ε : ℝ) :=
  ∀ z j, Integrable (fun s => risk (a s) (d s) z j) P ∧
    (∫ s, risk (a s) (d s) z j ∂P) ≤ ε

omit [IsProbabilityMeasure P] in
theorem mean_integral {f : Ω → X → ℝ} (p : Law X)
    (hf : ∀ x, Integrable (fun s => f s x) P) :
    Integrable (fun s => p.mean (f s)) P ∧
    (∫ s, p.mean (f s) ∂P) = p.mean (fun x => ∫ s, f s x ∂P) := by
  let g := fun x s => p.p x * f s x
  have hi (x) (_ : x ∈ univ) : Integrable (g x) P := (hf x).const_mul (p.p x)
  refine ⟨integrable_finset_sum univ hi,?_⟩
  unfold Law.mean
  rw [integral_finset_sum univ (f := g) hi]
  exact sum_congr rfl fun x _ => integral_const_mul ..

namespace Regular

variable (ha : Regular a)
include ha

omit [IsProbabilityMeasure P] ha in
/-- The error of the actual optimal decision rule based only on (U,M). -/
theorem error_integral (j : Fin k) :
    errorGivenMessage P a j = ∫ s, (fair k).mean (fun z =>
      (a s z).mean (fun m => err (predict (posterior (a s) m) j) (z j))) ∂P := by
  exact integral_congr_ae (ae_of_all _ fun s => bestError_attained (a s) j)

theorem predicted_error (h : Accurate P a d ε) (j : Fin k) :
    errorGivenMessage P a j ≤ ε := by
  let f := fun s z => risk (a s) (d s) z j
  obtain ⟨hi,he⟩ := mean_integral (f := f) (fair k) (P := P) (fun z => (h z j).1)
  refine (integral_mono (ha.best_integrable j) hi
    (fun s => bestError_le (a s) (d s) j)).trans (he.trans_le ?_)
  exact ((fair k).mono (fun z => (h z j).2)).trans_eq ((fair k).mean_const _)

/-- The binary Fano inequality for the optimal prediction of Zⱼ. -/
theorem bit_entropy_error (j : Fin k) :
    bitGivenMessage P a j ≤ h₂ (errorGivenMessage P a j) := by
  let e := fun s => bestError (a s) j
  have hr (s) : e s ∈ Set.Icc (0:ℝ) 1 := bestError_bounds (a s) j
  have hi : Integrable (binEntropy ∘ e) P :=
    bounded_integrable (binEntropy_continuous.measurable.comp (ha.best j))
      (B := log 2) (fun s => ⟨binEntropy_nonneg (hr s).1 (hr s).2,binEntropy_le_log_two⟩)
  have hj := strictConcave_binEntropy.concaveOn.le_map_integral
    binEntropy_continuous.continuousOn isClosed_Icc (ae_of_all P hr)
    (ha.best_integrable j) hi
  calc
    bitGivenMessage P a j ≤ ∫ s, h₂ (e s) ∂P :=
      integral_mono (ha.bit_integrable j) (hi.div_const (log 2))
        (fun s => afterBit_le (a s) j)
    _ = (∫ s, binEntropy (e s) ∂P) / log 2 := by
      unfold h₂
      rw [integral_div]
    _ ≤ _ := div_le_div_of_nonneg_right hj log_two_pos.le

theorem bit_upper (h : Accurate P a d ε) (he : ε < 1/2) (j : Fin k) :
    bitGivenMessage P a j ≤ h₂ ε :=
  (ha.bit_entropy_error j).trans (h₂_mono
    (integral_nonneg (fun s => (bestError_bounds (a s) j).1))
    (ha.predicted_error h j) he)

/-- Conditional entropy proof for arbitrary input-independent public coins,
stochastic encoding and a potentially randomized decoder. -/
theorem information_bound (h : Accurate P a d ε) (he : ε < 1/2) :
    Bounds P a ε :=
  ha.assemble (ha.predicted_error h) (ha.bit_upper h he)

end Regular

end
end FirstBatch.II.Information
