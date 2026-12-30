import FirstBatch.IV.Absolute
import FirstBatch.IV.Centered
import FirstBatch.IV.Brownian
import FirstBatch.IV.PathLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite probability measures and the integer-time grid process -/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section

namespace FiniteLaw
variable {Ω : Type*} [MeasurableSpace Ω] (P : FiniteLaw Ω)

/-- The atomic probability measure of a finite law. -/
def toMeasure : Measure Ω :=
  ∑ x ∈ P.atoms, ENNReal.ofReal (P.mass x) • Measure.dirac x

instance : IsProbabilityMeasure P.toMeasure := by
  constructor
  rw [toMeasure,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg P.nonneg,P.total,ENNReal.ofReal_one]

variable [MeasurableSingletonClass Ω]

lemma toMeasure_apply (s : Set Ω) :
    P.toMeasure s = ENNReal.ofReal (P.prob (· ∈ s)) := by
  rw [toMeasure,Measure.finset_sum_apply,prob,avg,ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun x hx => ?_
    by_cases h : x ∈ s <;> simp [Measure.smul_apply,Measure.dirac_apply,h]
  · intro x hx
    exact mul_nonneg (P.nonneg x hx) (by split <;> norm_num)

lemma toMeasure_real (s : Set Ω) :
    P.toMeasure.real s = P.prob (· ∈ s) := by
  rw [measureReal_def,toMeasure_apply,ENNReal.toReal_ofReal (P.prob_nonneg _)]

lemma ae_atoms : ∀ᵐ x ∂P.toMeasure, x ∈ P.atoms := by
  rw [ae_iff,toMeasure_apply]
  have he : P.prob (fun x => x ∈ {x | x ∉ P.atoms}) = 0 := by
    refine Eq.trans ?_ (P.avg_const 0)
    exact P.avg_congr fun x hx => by simp [hx]
  rw [he,ENNReal.ofReal_zero]

lemma integrable {E : Type*} [NormedAddCommGroup E] (f : Ω → E) :
    Integrable f P.toMeasure := by
  rw [toMeasure,integrable_finset_sum_measure]
  exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

lemma integral_eq (f : Ω → ℝ) : ∫ x, f x ∂P.toMeasure = P.avg f := by
  rw [toMeasure,integral_finset_sum_measure]
  · refine sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P.nonneg _ hx),
      smul_eq_mul]
  · exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

end FiniteLaw

namespace Grid

instance configMeasurable : MeasurableSpace Config := ⊤
instance configSingleton : MeasurableSingletonClass Config := ⟨fun _ => trivial⟩

/-- The observation at the nearest preceding integer time, in physical units. -/
def unitPath (μ₀ v₀ : ℝ) (M n : ℕ) (S : Config) (t : ℝ) : ℝ :=
  (F (S ∩ window 0 (⌊(n:ℝ)*t⌋₊ * M)) - μ₀ * ⌊(n:ℝ)*t⌋₊) / Real.sqrt (v₀*n)

/-- A functional limit statement with arbitrary increasing horizons and
meshes fine enough for the quantitative rate estimates. -/
def gridCLT {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (B : Ω → Trajectory)
    (μ₀ v₀ : ℝ) : Prop :=
  ∀ (N M : ℕ → ℕ), Tendsto N atTop atTop → (∀ i, 0 < M i) →
    (∀ i, (N i)^3 ≤ M i) →
    PathLimit (Set.Icc 0 1) atTop (fun i => (law (M i) (N i)).toMeasure)
      (fun i => unitPath μ₀ v₀ (M i) (N i)) Q B

end Grid
end
end FirstBatch.IV
