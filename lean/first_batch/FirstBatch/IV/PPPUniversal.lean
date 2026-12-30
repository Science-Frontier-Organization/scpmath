import FirstBatch.IV.PPPCloudSpace
import FirstBatch.IV.PPPIndependent

/-! # Poisson counts from the avoidance formulation for arbitrary processes -/

namespace FirstBatch.IV.Poisson.Process
open MeasureTheory ProbabilityTheory Finset Observation
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Cloud}
    {ρ : Measure Plane} {N : ℕ} {D : Set Plane}

theorem count_measurable (h : Process P A ρ) (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    Measurable (fun ω => countIn D (A N ω)) := by
  letI := space N
  exact (counts mD hD).comp (h.window_measurable N)

variable [IsProbabilityMeasure P]

theorem count_law (h : Process P A ρ) (hr : Intensity ρ)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    P.map (fun ω => countIn D (A N ω)) = poissonMeasure (ρ D).toNNReal := by
  let S : PPP.Source := ⟨ρ,hr⟩
  exact (h.same_observation_law (PPP.process S) (counts mD hD)).trans (PPP.count_law S mD hD)

theorem count_probability (h : Process P A ρ) (hr : Intensity ρ)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) (k : ℕ) :
    P {ω | countIn D (A N ω) = k} =
      ENNReal.ofReal (Real.exp (-(ρ.real D)) * (ρ.real D)^k / (k.factorial:ℝ)) := by
  have he := congrArg (fun μ : Measure ℕ => μ {k}) (h.count_law hr mD hD)
  dsimp only at he
  rw [Measure.map_apply (h.count_measurable mD hD) (measurableSet_singleton k),
    PPP.poisson_singleton,poissonPMFReal,ENNReal.coe_toNNReal_eq_toReal] at he
  exact he

variable {ι : Type*} [Fintype ι] {E : ι → Set Plane}

theorem counts_law (h : Process P A ρ) (hr : Intensity ρ)
    (mE : ∀ i, MeasurableSet (E i)) (hE : ∀ i, E i ⊆ triangle N)
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) :
    P.map (fun ω i => countIn (E i) (A N ω)) =
      Measure.pi (fun i => poissonMeasure (ρ (E i)).toNNReal) := by
  let S : PPP.Source := ⟨ρ,hr⟩
  letI := space N
  have mf : Measurable (fun C : Cloud => fun i => countIn (E i) C) :=
    measurable_pi_lambda _ fun i => counts (mE i) (hE i)
  exact (h.same_observation_law (PPP.process S) mf).trans (PPP.counts_law S mE hE hd)

theorem counts_independent (h : Process P A ρ) (hr : Intensity ρ)
    (mE : ∀ i, MeasurableSet (E i)) (hE : ∀ i, E i ⊆ triangle N)
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) :
    iIndepFun (fun i ω => countIn (E i) (A N ω)) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (h.count_measurable (mE i) (hE i)).aemeasurable),
    h.counts_law hr mE hE hd]
  exact congrArg Measure.pi (funext fun i => (h.count_law hr (mE i) (hE i)).symm)

theorem counts_windows_law (h : Process P A ρ) (hr : Intensity ρ)
    (mE : ∀ i, MeasurableSet (E i)) (n : ι → ℕ) (hE : ∀ i, E i ⊆ triangle (n i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) :
    P.map (fun ω i => countIn (E i) (A (n i) ω)) =
      Measure.pi (fun i => poissonMeasure (ρ (E i)).toNNReal) := by
  let M := Finset.univ.sup n
  have hb (i) : n i ≤ M := Finset.le_sup (f := n) (Finset.mem_univ i)
  refine Eq.trans (Measure.map_congr ?_)
    (h.counts_law hr mE (fun i => (hE i).trans (PPP.triangle_mono (hb i))) hd)
  filter_upwards [h.consistent] with ω hw
  funext i
  rw [hw _ _ (hb i)]
  unfold countIn
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,(hE i a.2).2.2⟩,a.2⟩⟩

end
end FirstBatch.IV.Poisson.Process
