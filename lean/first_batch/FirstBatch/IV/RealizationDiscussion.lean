import FirstBatch.IV.RealizationInput
import FirstBatch.IV.SampleRounded
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal FirstBatch.IV.Poisson

namespace FirstBatch.IV.Realization
noncomputable section

variable {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → Sample b} {μ σ v : ℝ} {ι : Type*} {l : Filter ι}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {B : Γ → Trajectory}

/-! §§8.1–8.2. The descriptive values concern the sample only. Replacing
the fixed predecessor by another independent history draw changes the law
already at step two. We make no assertion about its limiting behavior. -/

open Checks.Sample in
theorem descriptive_values :
    |2 * (mean sample1 / normalizer 1) - 1.86| < 0.01 ∧
    |sampleVariance sample1 / normalizer 1 - 0.09| < 0.01 := by
  obtain ⟨a,d⟩ := printed1
  rw [abs_lt] at a d
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The variant in §8.2, with *both* predecessors uniform at every update. -/
def twoRandom (u : Sample 2) : ℕ → ℕ
  | 0 => 1
  | i+1 => twoRandom u (u (i,0)).val + twoRandom u (u (i,1)).val
termination_by n => n
decreasing_by all_goals exact (u _).isLt

lemma second_iff (u : Sample 2) :
    twoRandom u 2 = 2 ↔ u (1,0) = 0 ∧ u (1,1) = 0 := by
  have a : twoRandom u 0 = 1 := by rw [twoRandom]
  have d : twoRandom u 1 = 2 := by
    rw [twoRandom]
    simp [Fin.val_eq_zero, a]
  rw [twoRandom]
  generalize u (1,0) = i
  generalize u (1,1) = j
  fin_cases i <;> fin_cases j <;> norm_num [a,d]

theorem two_random_probability :
    pointerLaw 2 {u | twoRandom u 2 = 2} = (4:ℝ≥0∞)⁻¹ := by
  let s : Finset (ℕ × Fin 2) := {(1,0),(1,1)}
  let t : (p : ℕ × Fin 2) → Set (Fin (p.1+1)) := fun _ => {0}
  have e : {u | twoRandom u 2 = 2} = Set.pi (s : Set (ℕ × Fin 2)) t := by
    ext u
    simp [second_iff, Set.mem_pi, s, t]
  have m (p : ℕ × Fin 2) : slotMeasure p (t p) = ((p.1:ℝ≥0∞)+1)⁻¹ :=
    (pointer_projection p (t p)).symm.trans (pointer_uniform p 0)
  rw [e, pointer_box]
  simp_rw [m]
  norm_num [s, ← ENNReal.mul_inv]

/-- This event is impossible with a deterministic predecessor, whatever
the distribution of the remaining pointer. -/
theorem predecessor_required :
    pointerLaw 2 {u | twoRandom u 2 = 2} = (4:ℝ≥0∞)⁻¹ ∧
    ∀ R : Measure (Sample 1), R {u | adder (history u) 2 = 2} = 0 := by
  refine ⟨two_random_probability, fun R => ?_⟩
  have e : {u : Sample 1 | adder (history u) 2 = 2} = ∅ := by
    ext u
    have h := adder_lower (history u) 2
    simp only [Set.mem_setOf_eq, Set.not_mem_empty, iff_false]
    omega
  rw [e, measure_empty]

end
end FirstBatch.IV.Realization
