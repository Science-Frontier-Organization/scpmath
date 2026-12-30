import FirstBatch.IV.ContinuousPrefix
import FirstBatch.IV.MeasureGlue
import FirstBatch.IV.JointLimit

/-! # Gluing the finite coupling to the two full probability spaces -/

open MeasureTheory Filter
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid Poisson

variable {b n : ℕ} {D : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)} {r : ℝ}

abbrev Rows (b n : ℕ) := ∀ p : slots b n, Fin (p.val.1+1)

def rows (b n : ℕ) : Sample b → Rows b n := (slots b n).restrict

lemma rows_measurable (b n : ℕ) : Measurable (rows b n) := (slots b n).measurable_restrict

def finiteRows (b n : ℕ) (z : Joint b) := rows b n (target z.x)

lemma finiteRows_measurable (b n : ℕ) : Measurable (finiteRows b n) :=
  fun _ _ => MeasurableSpace.measurableSet_top

lemma Coupling.rows_law (h : Coupling n r D Q) :
    Q.toMeasure.map (finiteRows b n) = (pointerLaw b).map (rows b n) := by
  ext E he
  rw [Measure.map_apply (finiteRows_measurable _ _) he,Measure.map_apply (rows_measurable _ _) he]
  apply h.pointer_measure (rows_measurable _ _ he)
  intro x y hxy
  have heq : rows b n x = rows b n y := funext fun p => hxy p.val p.property
  simp only [Set.mem_preimage,heq]

lemma Coupling.fine_map (h : Coupling n r D Q) :
    MeasurePreserving Joint.fine Q.toMeasure (fineLaw b n).toMeasure := by
  have hm : Measurable (@Joint.fine b) := fun _ _ => MeasurableSpace.measurableSet_top
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  exact h.grid_measure s

abbrev Extension (b : ℕ) (Ω : Type*) := (Joint b × Sample b) × Ω

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Cloud}

structure Linked (n : ℕ) (P : Measure Ω) (A : ℕ → Ω → Cloud)
    (Q : FiniteLaw (Joint b)) (R : Measure (Extension b Ω)) : Prop where
  prob : IsProbabilityMeasure R
  finite : MeasurePreserving (fun z => z.1.1) R Q.toMeasure
  discrete : MeasurePreserving (fun z => z.1.2) R (pointerLaw b)
  continuous : MeasurePreserving Prod.snd R P
  sample : ∀ᵐ z ∂R, ∀ i ≤ n, L (path z.1.1.x) i = L (history z.1.2) i
  points : ∀ᵐ z ∂R, z.1.1.fine = meshCloud b n A z.2

theorem Coupling.extend [IsProbabilityMeasure P] (h : Coupling n r D Q)
    (p : Process P A volume) : ∃ R, Linked n P A Q R := by
  obtain ⟨J,hJ,hj,hx,he⟩ := measure_glue (finiteRows_measurable _ _) (rows_measurable _ _) h.rows_law
  have he' : ∀ᵐ z ∂J, ∀ i ≤ n, L (path z.1.x) i = L (history z.2) i := by
    filter_upwards [he] with z hz i hi
    apply L_congr_prefix _ hi
    intro j hj
    exact congrFun hz ⟨j,hj⟩
  have hg := h.fine_map.comp hj
  have hp : MeasurePreserving (meshCloud b n A) P (fineLaw b n).toMeasure :=
    ⟨p.raster_measurable (mesh_pos b n) _, p.raster_law (mesh_pos b n) _⟩
  obtain ⟨R,hR,h₁,h₂,h₃⟩ := measure_glue hg.measurable hp.measurable
    (hg.map_eq.trans hp.map_eq.symm)
  exact ⟨R,hR,hj.comp h₁,hx.comp h₁,h₂,h₁.quasiMeasurePreserving.ae he',h₃⟩

def forget (z : Extension b Ω) : Sample b × Ω := (z.1.2,z.2)

lemma forget_measurable (b : ℕ) (Ω : Type*) [MeasurableSpace Ω] :
    Measurable (@forget b Ω) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

variable {R : Measure (Extension b Ω)}

lemma Linked.forget_law (h : Linked n P A Q R) :
    IsProbabilityMeasure (R.map forget) ∧
    MeasurePreserving Prod.fst (R.map forget) (pointerLaw b) ∧
    MeasurePreserving Prod.snd (R.map forget) P := by
  letI := h.prob
  have hm := forget_measurable b Ω
  refine ⟨isProbabilityMeasure_map hm.aemeasurable,⟨measurable_fst,?_⟩,measurable_snd,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact h.discrete.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact h.continuous.map_eq

end
end FirstBatch.IV.ClockGrid
