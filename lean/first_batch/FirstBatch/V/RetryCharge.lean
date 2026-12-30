import FirstBatch.V.RetrySeries

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

namespace Policy

variable {f : History → ℝ} (a : Policy f) {B : ℝ}

variable (κ : Kernel I ℕ) [IsMarkovKernel κ] (ν : Measure I) [IsProbabilityMeasure ν]
  (p : Profile I)

variable {c : ℝ}

theorem per_unit (g : Geometric κ) (hc : 0 ≤ c)
    (hk : ∀ x : Latent, (x.1:ℝ) * p.information x ≤ c)
    (h : a.Expected (experiment κ (p.law ν)) B) (i : ℕ) :
    (∫ w, a.income κ ν p i w ∂experiment κ (p.law ν)) ≤
    (∫ w, (a.effort w i:ℝ) ∂experiment κ (p.law ν)) * c := by
  let μ := experiment κ (p.law ν)
  apply le_of_tendsto (a.info_lim κ ν p i)
  apply Eventually.of_forall
  intro n
  have t := fun j (_ : j ∈ range n) => (a.test_info κ ν p i (j+1)).int μ
  have s := fun j (_ : j ∈ range n) => (a.test_debit c i (j+1)).int μ
  rw [integral_finset_sum _ t]
  refine (sum_le_sum (fun j _ => a.per_attempt κ ν p g hc hk i (Nat.succ_pos j))).trans ?_
  rw [←integral_finset_sum _ s,←integral_mul_const]
  refine integral_mono (integrable_finset_sum _ s) ((a.int_effort h i).mul_const _) ?_
  intro w
  dsimp only
  rw [a.debit_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) hc

/-- Charge the distinct first successes of the first n units to all
attempts. There is no bound on the largest unit identifier or duration. -/
theorem charge (g : Geometric κ) (hc : 0 ≤ c)
    (hk : ∀ x : Latent, (x.1:ℝ) * p.information x ≤ c)
    (h : a.Expected (experiment κ (p.law ν)) B) (n : ℕ) :
    ∫ w, (a.selected κ ν p).sum (signs κ ν p).K n w ∂experiment κ (p.law ν) ≤ B*c := by
  let μ := experiment κ (p.law ν)
  change (∫ w, ∑ i ∈ range n, a.income κ ν p i w ∂μ) ≤ B*c
  rw [integral_finset_sum _ (fun i _ => (a.test_income κ ν p i).int μ)]
  refine (sum_le_sum (fun i _ => a.per_unit κ ν p g hc hk h i)).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (a.mean_effort h _) hc

theorem chain (g : Geometric κ) (hc : 0 ≤ c)
    (hk : ∀ x : Latent, (x.1:ℝ) * p.information x ≤ c)
    (h : a.Expected (experiment κ (p.law ν)) B) :
    (a.selected κ ν p).relEntropy ≤ B*c :=
  (a.selected κ ν p).chain (a.stops κ ν p h) (a.charge κ ν p g hc hk h)

#print axioms chain

end Policy

end Retry

end
end FirstBatch.V
