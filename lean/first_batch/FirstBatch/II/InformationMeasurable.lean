import FirstBatch.II.InformationPrediction
import FirstBatch.II.Tapes

/-! # Measurability under an arbitrary public seed law -/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → Channel k b}

theorem mean_measurable {p : Ω → Law X} {f : Ω → X → ℝ}
    (hp : ∀ x, Measurable (fun s => (p s).p x))
    (hf : ∀ x, Measurable (fun s => f s x)) :
    Measurable (fun s => (p s).mean (f s)) :=
  univ.measurable_sum (fun x _ => (hp x).mul (hf x))

theorem entropy_measurable {p : Ω → Law X} (hp : ∀ x, Measurable (fun s => (p s).p x)) :
    Measurable (fun s => H (p s)) :=
  mean_measurable (p := p) (f := fun s x => -log₂ ((p s).p x)) hp
    (fun x => ((hp x).log.div measurable_const).neg)

theorem bounded_integrable {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (h : ∀ s, 0 ≤ f s ∧ f s ≤ B) : Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (h s).1]; exact (h s).2)

def Regular (a : Ω → Channel k b) : Prop :=
  ∀ z m, Measurable (fun s => (a s z).p m)

namespace Regular
variable (ha : Regular a)
include ha

theorem msg (m : Bits b) : Measurable (fun s => (sent (a s)).p m) :=
  mean_measurable (p := fun _ => fair k) (f := fun s z => (a s z).p m)
    (fun _ => measurable_const) (fun z => ha z m)

theorem post (m : Bits b) (z : Bits k) :
    Measurable (fun s => (posterior (a s) m).p z) := by
  simp only [posterior_apply]
  exact Measurable.ite (measurableSet_eq_fun (ha.msg m) measurable_const) measurable_const
    ((measurable_const.mul (ha z m)).div (ha.msg m))

theorem one (m : Bits b) (j : Fin k) (v : Bool) :
    Measurable (fun s => miss (posterior (a s) m) j v) :=
  mean_measurable (p := fun s => posterior (a s) m) (f := fun _ z => err v (z j))
    (ha.post m) (fun _ => measurable_const)

theorem optimal (m : Bits b) (j : Fin k) :
    Observable (fun s => predict (posterior (a s) m) j) := by
  let q := fun s => miss (posterior (a s) m) j false ≤ miss (posterior (a s) m) j true
  have hm : MeasurableSet {s | q s} :=
    measurableSet_le (ha.one m j false) (ha.one m j true)
  intro v
  cases v
  · convert hm using 1
    ext s
    simp [predict,q]
  · convert hm.compl using 1
    ext s
    simp [predict,q]

theorem best (j : Fin k) : Measurable (fun s => bestError (a s) j) := by
  simp only [bestError,predict_min]
  exact mean_measurable (p := fun s => sent (a s))
    (f := fun s m => min (miss (posterior (a s) m) j false)
      (miss (posterior (a s) m) j true))
    ha.msg (fun m => (ha.one m j false).min (ha.one m j true))

theorem best_integrable (j : Fin k) : Integrable (fun s => bestError (a s) j) P :=
  bounded_integrable (ha.best j) (fun s => bestError_bounds (a s) j)

theorem bit_integrable (j : Fin k) : Integrable (fun s => afterBit (a s) j) P := by
  apply bounded_integrable _ (fun s => afterBit_bounds (a s) j)
  refine mean_measurable (p := fun s => sent (a s))
    (f := fun s m => H (coordinate (posterior (a s) m) j)) ha.msg (fun m => ?_)
  simp only [entropy_as_error _ _ false,h₂]
  exact (binEntropy_continuous.measurable.comp (ha.one m j false)).div measurable_const

theorem after_integrable : Integrable (fun s => after (a s)) P :=
  bounded_integrable
    (mean_measurable (p := fun s => sent (a s)) (f := fun s m => H (posterior (a s) m))
      ha.msg (fun m => entropy_measurable (p := fun s => posterior (a s) m) (ha.post m)))
    (fun s => after_bounds (a s))

theorem message_integrable : Integrable (fun s => H (sent (a s))) P :=
  bounded_integrable (entropy_measurable (p := fun s => sent (a s)) ha.msg)
    (fun s => ⟨entropy_nonneg (sent (a s)),entropy_le_bits _⟩)

theorem encoding_integrable : Integrable (fun s => encoding (a s)) P :=
  bounded_integrable
    (mean_measurable (p := fun _ => fair k) (f := fun s z => H (a s z))
      (fun _ => measurable_const) (fun z => entropy_measurable (p := fun s => a s z) (ha z)))
    (fun s => encoding_bounds (a s))

end Regular

end
end FirstBatch.II.Information
