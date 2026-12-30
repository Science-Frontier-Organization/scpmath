import FirstBatch.IV.CLT
import FirstBatch.IV.PPPProcess
import FirstBatch.IV.ContinuousRates
import FirstBatch.IV.CLTPoissonMotion
import FirstBatch.IV.CLTPoissonWeakJ1

/-! # IV, Proposition 4.1. Functional CLT for the homogeneous Poisson model

The time parameter T is real. Both limits take place in the weak topology
of Borel probability measures, for the uniform metric on C[0,1] and the
J₁ metric on D[0,1], respectively. The two limits use the same Brownian path.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud}
    {Q : Measure Γ} [IsProbabilityMeasure Q] {B : Γ → Trajectory}
    {μ v : ℝ}

omit [IsProbabilityMeasure P] in
lemma Process.Y_regular (p : Process P A volume) (μ : ℝ) (hv : 0 < v) (T : ℝ) :
    ∀ᵐ ω ∂P, CadlagOnUnit (Y A μ v T ω) := by
  rcases le_total 0 T with hT|hT
  · exact p.consistent.mono fun _ hc => Y_cadlag hc hT μ v
  · apply ae_of_all
    intro ω
    have hd := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.le hT)
    rw [show Y A μ v T ω = fun _ => 0 by funext t; rw [Y,hd,div_zero]]
    exact cadlag_of_continuousOn continuousOn_const

omit [IsProbabilityMeasure Q] in
lemma brownian_toD (hB : StandardBrownian Q B 1) :
    AEMeasurable (fun ω => toD (B ω)) Q :=
  toD_aemeasurable (hB.paths.mono fun _ h => cadlag_of_continuousOn h)
    fun t ht => (hB.coord t ht).aemeasurable

theorem Process.weak_j1 (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    Tendsto (fun T : ℝ => dLaw P (toD_aemeasurable (p.Y_regular μ h.strict.2.2 T)
      (fun t _ => p.Y_coord μ v T t))) atTop (𝓝 (dLaw Q (brownian_toD hB))) :=
  weak_J1 (p.j1_limit h hB) (p.Y_regular μ h.strict.2.2)
    (fun T t _ => p.Y_coord μ v T t) fun t ht => (hB.coord t ht).aemeasurable

/-- Both assertions in Proposition 4.1, with the absolute rates and a
constructed standard Brownian motion. -/
theorem proposition41 (p : Process P A volume) :
    ∃ μ v : ℝ, ∃ h : Absolute μ v, Poisson.Rates P A μ v ∧ 0 < μ ∧ μ < 1 ∧ 0 < v ∧
      StandardBrownian Wiener.law Wiener.path 1 ∧
      Tendsto (fun T : ℝ => pathLaw P (pack_aemeasurable
        (ae_of_all P fun ω => (continuous_lineY A μ v T ω).continuousOn)
        (fun t _ => p.lineY_coord μ v T t))) atTop
        (𝓝 (pathLaw Wiener.law (brownian_pack Wiener.standard))) ∧
      Tendsto (fun T : ℝ => dLaw P (toD_aemeasurable (p.Y_regular μ h.strict.2.2 T)
        (fun t _ => p.Y_coord μ v T t))) atTop
        (𝓝 (dLaw Wiener.law (brownian_toD Wiener.standard))) := by
  obtain ⟨μ,v,h⟩ := absolute_exist
  exact ⟨μ,v,h,p.rates h,h.strict.1,h.strict.2.1,h.strict.2.2,Wiener.standard,
    p.weak_interpolation h Wiener.standard,p.weak_j1 h Wiener.standard⟩

/-- Neither random object needs to be supplied from outside the development. -/
theorem proposition41_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Ω → Cloud) (p : Process P A volume) (μ v : ℝ) (h : Absolute μ v),
      Poisson.Rates P A μ v ∧ 0 < μ ∧ μ < 1 ∧ 0 < v ∧
      StandardBrownian Wiener.law Wiener.path 1 ∧
      Tendsto (fun T : ℝ => pathLaw P (pack_aemeasurable
        (ae_of_all P fun ω => (continuous_lineY A μ v T ω).continuousOn)
        (fun t _ => p.lineY_coord μ v T t))) atTop
        (𝓝 (pathLaw Wiener.law (brownian_pack Wiener.standard))) ∧
      Tendsto (fun T : ℝ => dLaw P (toD_aemeasurable (p.Y_regular μ h.strict.2.2 T)
        (fun t _ => p.Y_coord μ v T t))) atTop
        (𝓝 (dLaw Wiener.law (brownian_toD Wiener.standard))) := by
  obtain ⟨Ω,m,P,A,hP,p⟩ := process_exists
  exact ⟨Ω,m,P,hP,A,p,proposition41 p⟩

#print axioms proposition41_exists



end
end FirstBatch.IV.Poisson
