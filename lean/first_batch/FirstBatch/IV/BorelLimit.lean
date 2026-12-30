import FirstBatch.IV.Main
import FirstBatch.IV.CLTPoisson
import FirstBatch.IV.ContinuousMoments

/-! # The main path laws as weak convergence of Borel probability measures

The level parameter used for the inverse path is restricted to nonnegative
values. Composing it with the positive part makes a law on the full real
parameter line and agrees with (1.10) for every nonnegative level.
-/

open MeasureTheory Filter Topology
open scoped Classical FirstBatch.IV.Poisson

namespace FirstBatch.IV
noncomputable section

variable {b : ℕ} {μ v σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

def logPathLaw (b n : ℕ) (μ σ : ℝ) :=
  Poisson.dLaw (pointerLaw b) (Poisson.toD_aemeasurable
    (X := fun ω => mainPath (history ω) μ σ n)
    (Eventually.of_forall fun _ => mainPath_cadlag ..)
    (fun t _ => (measurable_main b n μ σ t).aemeasurable))

def sqrtPathLaw (hB : StandardBrownian Q B 1) :=
  Poisson.dLaw Q (Poisson.toD_aemeasurable
    (hB.sqrt_paths.mono fun _ hω => cadlag_of_continuousOn hω)
    (fun t ht => (hB.sqrt_coord t ht).aemeasurable))

theorem ForwardLaw.weak_J1 {hB : StandardBrownian Q B 1}
    (h : ForwardLaw b μ σ hB) :
    Tendsto (fun n => logPathLaw b n μ σ) atTop (𝓝 (sqrtPathLaw hB)) :=
  Poisson.weak_J1 h.process
    (fun _ => Eventually.of_forall fun _ => mainPath_cadlag ..)
    (fun _ _ _ => (measurable_main ..).aemeasurable)
    (fun t ht => (hB.sqrt_coord t ht).aemeasurable)

lemma measurable_level (hb : 0 < b) (μ σ y u : ℝ) :
    Measurable (fun ω : Sample b => levelPath (history ω) hb μ σ y u) :=
  (measurable_of_countable
    (fun k : ℕ => ((k:ℝ) - (y*u/μ)^2) / (2*σ*μ^(-(5:ℝ)/2)*y^((3:ℝ)/2)))).comp
    (measurable_passage hb _)

def hittingLaw (hb : 0 < b) (μ σ y : ℝ) :=
  Poisson.dLaw (pointerLaw b) (Poisson.toD_aemeasurable
    (X := fun ω => levelPath (history ω) hb μ σ (max y 0))
    (Eventually.of_forall fun _ => levelPath_cadlag _ hb _ _ (le_max_right _ _))
    (fun t _ => (measurable_level hb _ _ _ t).aemeasurable))

def inversePathLaw (hB : StandardBrownian Q B 1) :=
  Poisson.dLaw Q (Poisson.toD_aemeasurable
    (X := fun ω => inverseLimit (B ω))
    (hB.paths.mono fun _ hω => cadlag_of_continuousOn (continuousOn_id.neg.mul hω))
    (fun t ht => ((hB.coord t ht).const_mul (-t)).aemeasurable))

omit [IsProbabilityMeasure Q] in
lemma PassageLaw.positive_level {hb : 0 < b} (h : PassageLaw hb μ σ Q B) :
    J1Limit atTop (pointerLaw b)
      (fun y ω => levelPath (history ω) hb μ σ (max y 0))
      Q (fun ω => inverseLimit (B ω)) := by
  refine ⟨Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    levelPath_cadlag _ _ _ _ (le_max_right _ _),h.process.2.1,fun E he => ?_⟩
  refine (h.process.2.2 E he).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  rw [max_eq_left hy]

theorem PassageLaw.weak_J1 {hb : 0 < b} (h : PassageLaw hb μ σ Q B) :
    Tendsto (hittingLaw hb μ σ) atTop (𝓝 (inversePathLaw h.brownian)) :=
  Poisson.weak_J1 h.positive_level
    (fun _ => Eventually.of_forall fun _ => levelPath_cadlag _ _ _ _ (le_max_right _ _))
    (fun _ t _ => (measurable_level hb _ _ _ t).aemeasurable)
    (fun t ht => ((h.brownian.coord t ht).const_mul (-t)).aemeasurable)

/-- The two conclusions on D, the interpolated limit on C, and every
assertion about moments and almost-sure convergence. -/
structure FullLaw (hb : 0 < b) (μ σ : ℝ) (hB : StandardBrownian Q B 1) : Prop where
  forward : ForwardLaw b μ σ hB
  passage : PassageLaw hb μ σ Q (fun ω => doubleLimit (B ω))
  forward_weak : Tendsto (fun n => logPathLaw b n μ σ) atTop (𝓝 (sqrtPathLaw hB))
  inverse_weak : Tendsto (hittingLaw hb μ σ) atTop (𝓝 (inversePathLaw passage.brownian))

theorem Grid.Absolute.full (h : Grid.Absolute μ v) (hb : 0 < b)
    (hB : StandardBrownian Q B 1) :
    FullLaw hb (drift b μ) (volatility b v) hB :=
  ⟨h.forward hb hB,h.passage hb hB,(h.forward hb hB).weak_J1,(h.passage hb hB).weak_J1⟩

/-- Identification with the rates of any realization of the homogeneous
continuous Poisson model. -/
theorem Poisson.Process.full {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ}
    [IsProbabilityMeasure P] {A : ℕ → Γ → Poisson.Cloud}
    (p : Poisson.Process P A volume) (r : Poisson.Rates P A μ v)
    (hb : 0 < b) (hB : StandardBrownian Q B 1) :
    FullLaw hb (drift b μ) (volatility b v) hB :=
  (p.rates_iff.mp r).full hb hB

/-- Unconditional joint theorem including existence of the point process,
the Brownian motion and the two absolute constants. -/
theorem logarithmic_invariance_and_first_passage :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (P : Measure Γ) (_ : IsProbabilityMeasure P)
      (A : ℕ → Γ → Poisson.Cloud) (μ v : ℝ),
      Poisson.Process P A volume ∧ Poisson.Rates P A μ v ∧ 0 < μ ∧ μ < 1 ∧ 0 < v ∧
      StandardBrownian Wiener.law Wiener.path 1 ∧
      ∀ b : ℕ, ∀ hb : 0 < b,
        drift b μ = 2 * μ * Real.sqrt b ∧ (volatility b v)^2 = 2 * v * Real.sqrt b ∧
        FullLaw hb (drift b μ) (volatility b v) Wiener.standard := by
  obtain ⟨Γ,mΓ,P,A,hP,p⟩ := Poisson.process_exists
  obtain ⟨μ,v,g,_⟩ := Grid.absolute_rates
  exact ⟨Γ,mΓ,P,hP,A,μ,v,p,p.rates g,g.strict.1,g.strict.2.1,g.strict.2.2,Wiener.standard,
    fun b hb => ⟨drift_eq _ _,volatility_sq _ g.strict.2.2.le,g.full hb Wiener.standard⟩⟩

end
end FirstBatch.IV
