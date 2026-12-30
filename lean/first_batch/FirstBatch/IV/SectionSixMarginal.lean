import FirstBatch.IV.Main
import FirstBatch.IV.ContinuousRates

/-! # Equation (6.29). The Gaussian parameter is the variance √t -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

def marginalLaw (b n : ℕ) (μ σ t : ℝ) :=
  probabilityLaw ((pointerLaw b).map (fun ω => mainPath (history ω) μ σ n t))
    (isProbabilityMeasure_map (measurable_main b n μ σ t).aemeasurable)

/-- The entire fixed-time assertion, including the degenerate marginal at zero. -/
theorem Grid.Absolute.equation629 (g : Grid.Absolute μ v) (hb : 0 < b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => marginalLaw b n (drift b μ) (volatility b v) t) atTop
      (𝓝 (probabilityLaw (gaussianReal 0 (Real.sqrt t).toNNReal) inferInstance)) := by
  have hB := Wiener.standard
  have e := (main_uniform hb g hB).eval ht
    (fun n => measurable_main b n (drift b μ) (volatility b v) t) (hB.sqrt_coord _ ht)
  have ht' : Real.sqrt t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one⟩
  have a : probabilityLaw (Wiener.law.map (fun ω => sqrtLimit (Wiener.path ω) t))
        (isProbabilityMeasure_map (hB.sqrt_coord _ ht).aemeasurable) =
      probabilityLaw (gaussianReal 0 (Real.sqrt t).toNNReal) inferInstance :=
    Subtype.ext (hB.marginal ht')
  rw [a] at e
  exact e

theorem Poisson.Process.equation629 (h : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => marginalLaw b n (drift b μ) (volatility b v) t) atTop
      (𝓝 (probabilityLaw (gaussianReal 0 (Real.sqrt t).toNNReal) inferInstance)) :=
  (h.rates_iff.mp r).equation629 hb ht

end
end FirstBatch.IV
