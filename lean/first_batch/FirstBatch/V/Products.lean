import FirstBatch.V.IID
import Mathlib.MeasureTheory.Integral.Prod

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable {β : Type*} [MeasurableSpace β]

theorem pull {μ : Measure α} {ν : Measure β} {g : α → β} (h : MeasurePreserving g μ ν)
    {f : β → ℝ} (m : Measurable f) : (∫ x, f (g x) ∂μ) = ∫ x, f x ∂ν := by
  rw [← integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]

theorem push_prob {μ : Measure α} {ν : Measure β} {g : α → β} (h : MeasurePreserving g μ ν)
    {s : Set β} (ms : MeasurableSet s) : μ.real (g ⁻¹' s) = ν.real s := by
  rw [Measure.real,← Measure.map_apply h.measurable ms,h.map_eq]
  rfl

def stream (f : α → β) (w : ℕ → α) (i : ℕ) := f (w i)

@[fun_prop] theorem stream_meas {f : α → β} (hf : Measurable f) :
    Measurable (stream f) := measurable_pi_lambda _ fun _ => hf.comp (measurable_pi_apply _)

theorem stream_law {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {f : α → β} (h : MeasurePreserving f μ ν) :
    MeasurePreserving (stream f) (iid μ) (iid ν) := by
  have m := stream_meas h.measurable
  refine ⟨m,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  have e : stream f ⁻¹' (Set.pi (↑s) t) = Set.pi (↑s) (fun i => f ⁻¹' t i) := rfl
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet ht),e,iid,
    Measure.infinitePi_pi _ (fun i hi => h.measurable (ht i hi))]
  exact prod_congr rfl (fun i hi => by rw [←Measure.map_apply h.measurable (ht i hi), h.map_eq])

def refresh (i : ℕ) (p : (ℕ → α) × α) := Function.update p.1 i p.2

@[fun_prop] theorem refresh_meas (i : ℕ) : Measurable (refresh (α:=α) i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j=i
  · subst j
    simp only [refresh,Function.update_self]
    exact measurable_snd
  · simp only [refresh,Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem refresh_law (i : ℕ) :
    MeasurePreserving (refresh i) ((iid μ).prod μ) (iid μ) := by
  refine ⟨refresh_meas i,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply (refresh_meas i) (MeasurableSet.pi s.countable_toSet ht)]
  have e : refresh i ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.erase i)) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext p
    constructor
    · intro h
      change ∀ j ∈ s, Function.update p.1 i p.2 j ∈ t j at h
      constructor
      · intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        simpa [Function.update_of_ne ne] using h j mem
      · split_ifs with hi
        · simpa using h i hi
        · exact Set.mem_univ _
    · rintro ⟨a,b⟩ j hj
      change Function.update p.1 i p.2 j ∈ t j
      by_cases hz : j=i
      · subst j
        simpa [show i ∈ s from hj] using b
      · rw [Function.update_of_ne hz]
        exact a j (mem_erase.mpr ⟨hz,hj⟩)
  rw [e,Measure.prod_prod,iid,Measure.infinitePi_pi _
    (fun j hj => ht j (mem_of_mem_erase hj))]
  split_ifs with hi
  · exact prod_erase_mul _ _ hi
  · rw [erase_eq_of_not_mem hi,measure_univ,mul_one]

theorem resample (i : ℕ) {f : (ℕ → α) → ℝ} (mf : Measurable f) (hf : Integrable f (iid μ)) :
    (∫ w, f w ∂iid μ) = ∫ w, ∫ x, f (Function.update w i x) ∂μ ∂iid μ := by
  have h := refresh_law μ i
  have q := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  exact (pull h mf).symm.trans (integral_prod _ q)

end
end FirstBatch.V
