import FirstBatch.V.Accounting
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}
namespace Selection
variable (s : Selection d) {f : (ℕ → α) → ℝ}

open Topology
variable [IsProbabilityMeasure μ]

/-- Integrable bound on the number of revealed fresh cases, allowing
exceptional nonterminating paths. Arbitrary identifiers, no fixed depth. -/
def Stops : Prop := ∃ total : (ℕ → α) → ℝ, Integrable total (iid μ) ∧
  ∀ᵐ w ∂iid μ, (s.seen w).Finite ∧ ∀ n, (s.count n w:ℝ) ≤ total w

theorem tail_zero (p : Test f) (hs : s.Stops) :
    Tendsto (fun n => ∫ w, s.tailTerm f n w ∂iid μ) atTop (𝓝 0) := by
  obtain ⟨T,Ti,E⟩ := hs
  obtain ⟨C,hC⟩ := p.bound
  obtain ⟨D,hD⟩ := d.testL.bound
  let dom (w) := (1+C) + T w * |D|
  have m (n : ℕ) : Test (s.tailTerm f n) :=
    (((Test.const 1).add p).sub (s.test_sum d.testL n)).on_set (s.meas_covered n).compl
  have b (n : ℕ) : ∀ᵐ w ∂iid μ, ‖s.tailTerm f n w‖ ≤ dom w := by
    filter_upwards [E] with w hw
    have e := (s.sum_bound (fun x => (hD x).trans (le_abs_self D)) n w).trans
      (mul_le_mul_of_nonneg_right (hw.2 n) (abs_nonneg D))
    rw [tailTerm,Real.norm_eq_abs]
    by_cases h : w ∈ s.covered n
    · rw [Set.indicator_of_not_mem (show w ∉ (s.covered n)ᶜ from not_not.mpr h),abs_zero]
      unfold dom
      linarith [hC w,abs_nonneg (f w),abs_nonneg (s.sum d.L n w)]
    · rw [Set.indicator_of_mem (show w ∈ (s.covered n)ᶜ from h)]
      refine (abs_sub _ _).trans (add_le_add ?_ e)
      simpa using (abs_add_le 1 (f w)).trans (add_le_add le_rfl (hC w))
  have t : ∀ᵐ w ∂iid μ, Tendsto (fun n => s.tailTerm f n w) atTop (𝓝 0) := by
    filter_upwards [E] with w hw
    obtain ⟨N,hN⟩ := exists_nat_subset_range hw.1.toFinset
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have z : w ∈ s.covered n := by
      intro i hi
      exact range_mono hn (hN (hw.1.mem_toFinset.mpr hi))
    exact (Set.indicator_of_not_mem (show w ∉ (s.covered n)ᶜ from not_not.mpr z) _).symm
  have g := tendsto_integral_of_dominated_convergence
    (F:=s.tailTerm f) (f:=fun _ => (0:ℝ)) dom
    (fun n => (m n).meas.aestronglyMeasurable)
    ((integrable_const _).add (Ti.mul_const _)) b t
  simpa using g

/-- No assumption on the sign of the random likelihood increments.
This is the integrated chain inequality for every bounded transcript test. -/
theorem account {R : ℝ} (hs : s.Stops)
    (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R)
    (p : Test f) (rf : s.Reads f) :
    1 + (∫ w, f w ∂iid μ) - (∫ w, exp (f (d.all w)) ∂iid μ) ≤ R := by
  have lim := (s.tail_zero p hs).const_add R
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro n
  linarith only [s.finite_account n p rf,hK n]

/-- Relative entropy in its variational form, restricted to the
observable σ-field. The real supremum is used only with a finite bound. -/
def relEntropy : ℝ :=
  sSup {y : ℝ | ∃ f, Test f ∧ s.Reads f ∧
    y = 1 + (∫ w, f w ∂iid μ) - (∫ w, exp (f (d.all w)) ∂iid μ)}

theorem chain {R : ℝ} (hs : s.Stops)
    (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R) :
    s.relEntropy ≤ R := by
  apply csSup_le
  · exact ⟨_,_,Test.zero,fun _ _ _ _ => rfl,rfl⟩
  · rintro _ ⟨_,p,hf,rfl⟩
    exact s.account hs hK p hf

theorem test_le_kl {R : ℝ} (hs : s.Stops)
    (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R) (p : Test f) (rf : s.Reads f) :
    1 + (∫ w, f w ∂iid μ) - (∫ w, exp (f (d.all w)) ∂iid μ) ≤ s.relEntropy := by
  unfold relEntropy
  refine le_csSup ?_ ⟨_,p,rf,rfl⟩
  use R
  rintro _ ⟨_,q,h,rfl⟩
  exact s.account hs hK q h

#print axioms chain
end Selection

end
end FirstBatch.V
