import FirstBatch.V.Round
import Mathlib.MeasureTheory.Integral.Prod

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

variable (P : Measure Case) [IsProbabilityMeasure P] {H : ℕ}

theorem cost_int (h : 0 < H) : Integrable (cost H) (experiment P) :=
  bounded_int (C:=(H:ℝ)) (meas_cost H) (fun x =>
    ⟨(cost_bounds h).nonneg x,(cost_bounds h).hi x⟩)

theorem obs_mean (H : ℕ) : ∫ x, obs H x ∂experiment P = lowerMean (some H) P := by
  rw [integral_prod _ ((obs_lp P H).integrable one_le_two)]
  simp only [(cond_obs H _).1,lowerMean]

theorem proxy_mean (h : 0 < H) :
    ∫ x, proxy H x ∂experiment P = mass (some H) (marginal P) := by
  rw [integral_prod _ ((proxy_lp P H).integrable one_le_two),mass,marginal_integral]
  simp only [(cond_proxy h _).1]

theorem int_root (H : ℕ) : Integrable (fun x : Case => root H x.1) P :=
  bounded_int ((measurable_of_countable (root H)).comp measurable_fst)
    (C:=√(H:ℝ)) (fun x => billed_root H x.1)

theorem obs_second (H : ℕ) :
    ∫ x, obs H x ^ 2 ∂experiment P ≤ half H (marginal P) := by
  have i := (obs_lp P H).integrable_sq
  rw [integral_prod _ i,half,marginal_integral]
  exact integral_mono i.integral_prod_left (int_root P H) (fun x => (cond_obs H x).2)

theorem proxy_second (h : 0 < H) :
    ∫ x, proxy H x ^ 2 ∂experiment P ≤ half H (marginal P) := by
  have i := (proxy_lp P H).integrable_sq
  rw [integral_prod _ i,half,marginal_integral]
  exact integral_mono i.integral_prod_left (int_root P H) (fun x => (cond_proxy h x).2)

theorem mean_cost (h : 0 < H) :
    half H (marginal P) ≤ (∫ x, cost H x ∂experiment P) ∧
    (∫ x, cost H x ∂experiment P) ≤ 2 * half H (marginal P) := by
  have i := cost_int P h
  rw [integral_prod _ i,half,marginal_integral,←integral_const_mul]
  constructor
  · refine integral_mono (int_root P H) i.integral_prod_left fun x => ?_
    rw [cond_cost]
    exact (series_bounds _).1
  · refine integral_mono i.integral_prod_left ((int_root P H).const_mul _) fun x => ?_
    rw [cond_cost]
    exact (series_bounds _).2

theorem lemma41 (h : 0 < H) :
    let R := experiment P
    let a := half H (marginal P)
    (∫ x, obs H x ∂R) = lowerMean (some H) P ∧
    (∫ x, proxy H x ∂R) = mass (some H) (marginal P) ∧
    (∫ x, obs H x ^ 2 ∂R) ≤ a ∧ (∫ x, proxy H x ^ 2 ∂R) ≤ a ∧
    a ≤ (∫ x, cost H x ∂R) ∧ (∫ x, cost H x ∂R) ≤ 2*a ∧
    ∀ x, 1 ≤ cost H x ∧ cost H x ≤ H :=
  ⟨obs_mean P _,proxy_mean P h,obs_second P _,proxy_second P h,(mean_cost P h).1,
    (mean_cost P h).2,fun x => ⟨(cost_bounds h).lo x,(cost_bounds h).hi x⟩⟩

#print axioms lemma41

end
end FirstBatch.V
