import FirstBatch.IV.RealizationInput

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal FirstBatch.IV.Poisson

namespace FirstBatch.IV.Realization
noncomputable section

variable {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → Sample b} {μ σ v : ℝ} {ι : Type*} {l : Filter ι}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {B : Γ → Trajectory}

variable {E : Type*} [MeasurableSpace E] {f : Sample b → E}

lemma Pointers.ident (u : Pointers P U) (m : AEMeasurable f (pointerLaw b)) :
    IdentDistrib (f ∘ U) f P (pointerLaw b) := by
  have h := u.preserves
  refine ⟨m.comp_quasiMeasurePreserving h.quasiMeasurePreserving, m, ?_⟩
  have a : AEMeasurable f (P.map U) := by rw [h.map_eq]; exact m
  rw [← AEMeasurable.map_map_of_aemeasurable a h.aemeasurable, h.map_eq]

lemma Pointers.moments (u : Pointers P U) {X : ι → Sample b → ℝ} {Y : Γ → ℝ}
    (m : ∀ i, Measurable (X i)) (t : MomentConvergence l (pointerLaw b) X Q Y) :
    MomentConvergence l P (fun i ω => X i (U ω)) Q Y := by
  constructor
  · intro p
    refine (t.1 p).congr' (Eventually.of_forall fun i => ?_)
    exact (u.ident ((m i).pow_const p).aemeasurable).integral_eq.symm
  · intro r hr
    refine (t.2 r hr).congr' (Eventually.of_forall fun i => ?_)
    exact (u.ident ((m i).abs.pow_const r).aemeasurable).integral_eq.symm

variable [IsProbabilityMeasure P]

/-- Law taken on the given space, with the random quantity evaluated at its draws. -/
def Pointers.law (u : Pointers P U) (m : AEMeasurable f (pointerLaw b)) :=
  probabilityLaw (P.map (f ∘ U)) (isProbabilityMeasure_map
    (m.comp_quasiMeasurePreserving u.preserves.quasiMeasurePreserving))

lemma Pointers.law_eq (u : Pointers P U) (m : AEMeasurable f (pointerLaw b)) :
    u.law m = probabilityLaw ((pointerLaw b).map f) (isProbabilityMeasure_map m) :=
  ProbabilityMeasure.toMeasure_injective (u.ident m).map_eq

lemma Pointers.normal (u : Pointers P U) {X : ℕ → Sample b → ℝ}
    (t : NormalLimit (pointerLaw b) X) : NormalLimit P (fun i ω => X i (U ω)) := by
  obtain ⟨m, ht⟩ := t
  refine ⟨fun i => (m i).comp u.preserves.measurable,
    ht.congr' (Eventually.of_forall fun i => ?_)⟩
  exact (u.law_eq (m i).aemeasurable).symm

def Pointers.forwardPath (u : Pointers P U) (μ σ : ℝ) (n : ℕ) :=
  u.law (Poisson.toD_aemeasurable
    (X := fun ω => mainPath (history ω) μ σ n)
    (Eventually.of_forall fun _ => mainPath_cadlag ..)
    (fun t _ => (measurable_main b n μ σ t).aemeasurable))

def Pointers.interpolation (u : Pointers P U) (μ σ : ℝ) (n : ℕ) :=
  u.law (Poisson.pack_aemeasurable (X := fun ω => logLine (history ω) μ σ n)
    (Eventually.of_forall fun _ => (logLine_continuous ..).continuousOn)
    (fun t _ => (measurable_line b n μ σ t).aemeasurable))

def Pointers.inversePath (u : Pointers P U) (hb : 0 < b) (μ σ y : ℝ) :=
  u.law (Poisson.toD_aemeasurable
    (X := fun ω => levelPath (history ω) hb μ σ (max y 0))
    (Eventually.of_forall fun _ => levelPath_cadlag _ hb _ _ (le_max_right _ _))
    (fun t _ => (measurable_level hb _ _ _ t).aemeasurable))

theorem Pointers.forwardPath_eq (u : Pointers P U) (μ σ : ℝ) (n : ℕ) :
    u.forwardPath μ σ n = logPathLaw b n μ σ := u.law_eq _

theorem Pointers.interpolation_eq (u : Pointers P U) (μ σ : ℝ) (n : ℕ) :
    u.interpolation μ σ n = lineLaw b n μ σ := u.law_eq _

theorem Pointers.inversePath_eq (u : Pointers P U) (hb : 0 < b) (μ σ y : ℝ) :
    u.inversePath hb μ σ y = hittingLaw hb μ σ y := u.law_eq _

end
end FirstBatch.IV.Realization
