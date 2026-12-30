import FirstBatch.IV.BoxJoint
import FirstBatch.IV.PPPAddPoint

/-! # Sharing all Poisson observations between arbitrary realizations

A countable observation consists of the n+1 packing counts at the exact
clocks. Their joint law is fixed by the void probabilities of the cloud.
-/

open MeasureTheory Filter
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson

noncomputable section
open ClockGrid

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {P : Measure Ω} {A : ℕ → Ω → Cloud} {Q : Measure Γ} {B : ℕ → Γ → Cloud}
  {b n N : ℕ} {t : ℝ}

lemma number_measurable (ht : t < N) :
    Measurable[Observation.space N] (AddOne.number 0 t) := by
  letI := Observation.space N
  have hm : Measurable (fun C => Real.exp (AddOne.H 0 t C)) :=
    (AddOne.H_measurable le_rfl ht).exp
  apply measurable_to_countable'
  intro k
  have he : (AddOne.number 0 t) ⁻¹' {k} =
      (fun C => Real.exp (AddOne.H 0 t C)) ⁻¹' {(k:ℝ)} := by
    ext
    simp [AddOne.exp_H]
  rw [he]
  exact hm (measurableSet_singleton _)

def observedCounts (b n : ℕ) (C : Cloud) : Fin (n+1) → ℕ :=
  fun i => AddOne.number 0 (clock b (i.val+1)) C

lemma clock_before (b : ℕ) {i n : ℕ} (hi : i ≤ n) :
    clock b (i+1) < horizon b n := by
  have h := clock_mono b (Nat.succ_le_succ hi)
  linarith [horizon_ge b n]

lemma counts_measurable (b n : ℕ) :
    Measurable[Observation.space (horizon b n)] (observedCounts b n) := by
  letI := Observation.space (horizon b n)
  exact measurable_pi_lambda _ fun i => number_measurable (clock_before b (Nat.le_of_lt_succ i.isLt))

omit [MeasurableSpace Ω] in
lemma log_counts {ω : Ω} (h : coherent A ω) (b n : ℕ) (i : Fin (n+1)) :
    F A ω (clock b (i.val+1)) =
      Real.log (observedCounts b n (A (horizon b n) ω) i) :=
  logZ_window h (clock_before b (Nat.le_of_lt_succ i.isLt)) 0

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A single measure glues both realizations and identifies all n+1
readings simultaneously, including the offset first clock. -/
theorem Process.glue_clocks (h : Process P A volume) (g : Process Q B volume) (b n : ℕ) :
    ∃ R : Measure (Ω × Γ), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R P ∧ MeasurePreserving Prod.snd R Q ∧
      ∀ᵐ z ∂R, ∀ i ≤ n, F A z.1 (clock b (i+1)) = F B z.2 (clock b (i+1)) := by
  letI := Observation.space (horizon b n)
  have hh := h.same_observation_law g (counts_measurable b n)
  obtain ⟨R,hR,hx,hy,hz⟩ := measure_glue
    ((counts_measurable b n).comp (h.window_measurable _))
    ((counts_measurable b n).comp (g.window_measurable _)) hh
  refine ⟨R,hR,hx,hy,?_⟩
  filter_upwards [hz,hx.quasiMeasurePreserving.ae h.consistent,
    hy.quasiMeasurePreserving.ae g.consistent] with z he ha hb i hi
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (log_counts ha b n j).trans ((congrArg (fun k : ℕ => Real.log k)
    (congrFun he j)).trans (log_counts hb b n j).symm)

end
end FirstBatch.IV.Poisson
