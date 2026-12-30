import FirstBatch.V.AuditRenewal
import FirstBatch.V.RetrySimulation

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After

/-! §8.1. First tosses up to the first success, then fresh independent
tosses with the same propensity. Each deterministic cut preserves the
joint law. This permits a separate calculation on every first-hit event. -/

def split (x : Tape) : I × Tape := (x 0, fun j => x (j+1))

theorem split_law : MeasurePreserving split randomTape (volume.prod randomTape) := by
  have m : Measurable split :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (j+1))
  have e : split ∘ (fun p : I × Tape => Audit.prepend p.1 p.2) = id := rfl
  refine ⟨m,?_⟩
  change (iid (volume : Measure I)).map _ = _
  rw [← (Audit.prepend_law volume).map_eq,Measure.map_map m Audit.meas_prepend,e,Measure.map_id]

def splice (k : ℕ) (p : Tape × Tape) : Tape := fun i => if i < k then p.1 i else p.2 i

lemma splice_meas (k : ℕ) : Measurable (splice k) := by
  apply measurable_pi_lambda
  intro i
  unfold splice
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem splice_law (k : ℕ) :
    MeasurePreserving (splice k) (randomTape.prod randomTape) randomTape := by
  refine ⟨splice_meas k,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  let u := s.filter fun i => i < k
  let v := s.filter fun i => ¬i < k
  have e : splice k ⁻¹' Set.pi (↑s) t = Set.pi (↑u) t ×ˢ Set.pi (↑v) t := by
    ext p
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨a,b⟩ := mem_filter.mp hi
        simpa only [splice,if_pos b] using h i a
      · intro i hi
        obtain ⟨a,b⟩ := mem_filter.mp hi
        simpa only [splice,if_neg b] using h i a
    · rintro ⟨a,b⟩ i hi
      by_cases h : i < k
      · simpa only [splice,if_pos h] using a i (mem_filter.mpr ⟨hi,h⟩)
      · simpa only [splice,if_neg h] using b i (mem_filter.mpr ⟨hi,h⟩)
  rw [Measure.map_apply (splice_meas k) (MeasurableSet.pi s.countable_toSet ht),
    e,Measure.prod_prod]
  have mu : randomTape (Set.pi (↑u) t) = ∏ i ∈ u, volume (t i) :=
    Measure.infinitePi_pi _ (fun i hi => ht _ (mem_filter.mp hi).1)
  have mv : randomTape (Set.pi (↑v) t) = ∏ i ∈ v, volume (t i) :=
    Measure.infinitePi_pi _ (fun i hi => ht _ (mem_filter.mp hi).1)
  rw [mu,mv]
  exact prod_filter_mul_prod_filter_not _ _ _

abbrev Bits := ℕ → Bool

def coinAt (q x : I) : Bool := if x ∈ success q then true else false
def rawBits (q : I) (u : Tape) : Bits := fun i => coinAt q (u i)

def bits (q : I) (t : ℕ) (u : Tape) : Bits := fun i =>
  if t = 0 ∨ i+1 < t then false else if t = i+1 then true else coinAt q (u i)

lemma coin_meas {q x : α → I} (p : Measurable q) (r : Measurable x) :
    Measurable fun a => coinAt (q a) (x a) := by
  have h : MeasurableSet {a | x a ∈ success (q a)} :=
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp p)).inter
      (measurableSet_le (measurable_subtype_coe.comp r) (measurable_subtype_coe.comp p))
  exact Measurable.ite h measurable_const measurable_const

lemma bits_meas {q : α → I} {t : α → ℕ} {u : α → Tape}
    (p : Measurable q) (r : Measurable t) (s : Measurable u) :
    Measurable fun a => bits (q a) (t a) (u a) := by
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite ((r (measurableSet_singleton 0)).union
    (measurableSet_lt measurable_const r)) measurable_const
    (Measurable.ite (r (measurableSet_singleton _)) measurable_const
      (coin_meas p ((measurable_pi_apply i).comp s)))

lemma raw_meas (q : I) : Measurable (rawBits q) :=
  measurable_pi_lambda _ fun i => coin_meas measurable_const (measurable_pi_apply i)

#print axioms splice_law
#print axioms split_law

end Retry.After

end
end FirstBatch.V
