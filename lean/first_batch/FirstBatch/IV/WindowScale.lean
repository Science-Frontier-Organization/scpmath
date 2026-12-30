import FirstBatch.IV.PPPWindow
import FirstBatch.IV.ContinuousRates

/-! # The two distinct orders of growth in §2.5

For the full triangular window, the expected number of points divided by
the time length tends to infinity. It is the expected logarithm of the
packing count that has a finite positive limit after this normalization.
-/

open MeasureTheory Filter Topology

namespace FirstBatch.IV.Poisson

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {μ v : ℝ}

def expectedSize (P : Measure Ω) (A : ℕ → Ω → Cloud) (t : ℝ) :=
  ∫ ω, ((windowPoints 0 t (A (⌈t⌉₊ + 1) ω)).card : ℝ) ∂P

theorem Process.expectedSize_eq (h : Process P A volume) {t : ℝ} (ht : 0 ≤ t) :
    expectedSize P A t = t^2 / 2 := by
  have he : t < ((⌈t⌉₊+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith [Nat.le_ceil t]
  simpa only [expectedSize,sub_zero] using (h.window_count_mean (le_refl 0) ht he).2

theorem Process.count_div_length (h : Process P A volume) :
    Tendsto (fun t => expectedSize P A t / t) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*C)] with t ht hc
  rw [h.expectedSize_eq ht.le,le_div_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_right hc ht.le]

theorem Process.no_linear_window_count (h : Process P A volume) :
    ¬ ∃ C : ℝ, ∀ᶠ t in atTop, expectedSize P A t ≤ C*t := by
  rintro ⟨C,hC⟩
  obtain ⟨t,ht,hu,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and (hC.and
    (h.count_div_length.eventually (eventually_gt_atTop C)))).exists
  exact not_le_of_gt hv ((div_le_iff₀ ht).mpr hu)

theorem Process.window_scales (h : Process P A volume) (r : Rates P A μ v) :
    Tendsto (fun t => expectedSize P A t / t^2) atTop (𝓝 (1/2)) ∧
    Tendsto (fun t => m P A t / t) atTop (𝓝 μ) ∧
    Tendsto (fun t => Real.sqrt (V P A t) / Real.sqrt t) atTop (𝓝 (Real.sqrt v)) ∧
    0 < μ ∧ μ < 1 ∧ 0 < v := by
  refine ⟨?_,r.1,?_,h.lemma33 r⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [h.expectedSize_eq ht.le]
    field_simp
  · apply r.2.sqrt.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact Real.sqrt_div' _ ht

end
end FirstBatch.IV.Poisson
