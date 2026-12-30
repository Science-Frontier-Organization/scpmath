import FirstBatch.V.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real

/-- Real bounded measurable tests, used in the dual formula for KL. -/
structure Test (f : α → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace Test
variable {f g : α → ℝ} {β : Type*} [MeasurableSpace β]
theorem int (p : Test f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,h⟩ := p.bound
  rw [←memLp_one_iff_integrable]
  exact MemLp.of_bound p.meas.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem const (x : ℝ) : Test (fun _ : α => x) :=
  ⟨measurable_const,|x|,fun _ => le_rfl⟩

theorem zero : Test (fun _ : α => (0:ℝ)) := const 0

theorem comp (p : Test f) {g : β → α} (m : Measurable g) : Test (fun x => f (g x)) :=
  ⟨p.meas.comp m, by obtain ⟨C,h⟩ := p.bound; exact ⟨C,fun x => h (g x)⟩⟩

theorem mul (p : Test f) (q : Test g) : Test (fun x => f x * g x) := by
  obtain ⟨C,h⟩ := p.bound
  obtain ⟨D,k⟩ := q.bound
  refine ⟨p.meas.mul q.meas,C*D,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

theorem add (p : Test f) (q : Test g) : Test (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := p.bound
  obtain ⟨D,k⟩ := q.bound
  exact ⟨p.meas.add q.meas,C+D,fun x => (abs_add_le ..).trans (add_le_add (h x) (k x))⟩

theorem neg (p : Test f) : Test (fun x => -f x) := by
  obtain ⟨C,h⟩ := p.bound
  exact ⟨p.meas.neg,C,fun x => (abs_neg _).le.trans (h x)⟩

theorem sub (p : Test f) (q : Test g) : Test (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

theorem exponential (p : Test f) : Test (fun x => exp (f x)) := by
  obtain ⟨C,h⟩ := p.bound
  refine ⟨p.meas.exp,exp C,fun x => ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (h x))

theorem on_set (p : Test f) {s : Set α} (ms : MeasurableSet s) : Test (s.indicator f) := by
  obtain ⟨C,h⟩ := p.bound
  refine ⟨p.meas.indicator ms,C,fun x => ?_⟩
  by_cases h' : x ∈ s
  · rw [Set.indicator_of_mem h']
    exact h x
  rw [Set.indicator_of_not_mem h',abs_zero]
  exact (abs_nonneg _).trans (h x)

theorem sum {ι : Type*} (s : Finset ι) {z : ι → α → ℝ} (h : ∀ i, Test (z i)) :
    Test (fun x => ∑ i ∈ s, z i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem prob {s : Set α} (ms : MeasurableSet s) :
    Test (s.indicator (fun _ => 1 : α → ℝ)) :=
  (const _).on_set ms
end Test

end
end FirstBatch.V
