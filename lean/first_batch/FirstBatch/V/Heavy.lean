import FirstBatch.V.Tails

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

/-- A concrete finite-a.s. cost with tail 1/(n+1). The value at the
null seed is fixed at one. -/
def heavyDraw (u : I) := max 1 ⌊(u:ℝ)⁻¹⌋₊
theorem heavy_meas : Measurable heavyDraw := by
  unfold heavyDraw
  fun_prop

def heavyLaw := (volume : Measure I).map heavyDraw
instance heavy_prob : IsProbabilityMeasure heavyLaw :=
  ⟨by rw [heavyLaw,Measure.map_apply heavy_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem heavy_fin : finiteTimes heavyLaw := by
  rw [finiteTimes,heavyLaw,ae_map_iff heavy_meas.aemeasurable
    (Set.to_countable _).measurableSet]
  exact Eventually.of_forall fun x => ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_left ..))

theorem heavy_tail {n : ℕ} (hn : 0 < n) :
    heavyLaw.real {t | n < t} = 1/((n:ℝ)+1) := by
  have u : ∀ᵐ x : I ∂volume, (x:ℝ) ≠ 0 := by
    have z := coin 0 le_rfl zero_le_one
    apply ae_iff.mpr
    apply measure_mono_null (t:={x : I | (x:ℝ) ≤ 0})
    · exact fun x hx => le_of_eq (not_not.mp hx)
    exact (ENNReal.toReal_eq_zero_iff _).mp z |>.resolve_right (measure_ne_top _ _)
  have e : heavyDraw ⁻¹' {t | n < t} =ᵐ[volume] {x : I | (x:ℝ) ≤ 1/((n:ℝ)+1)} := by
    filter_upwards [u] with x hx
    have a := lt_of_le_of_ne x.2.1 hx.symm
    apply propext
    change n < heavyDraw x ↔ (x:ℝ) ≤ 1/((n:ℝ)+1)
    rw [heavyDraw,lt_max_iff,or_iff_right (not_lt.mpr (show 1 ≤ n from hn))]
    rw [←Nat.succ_le_iff,Nat.le_floor_iff (inv_nonneg.mpr a.le),Nat.cast_succ,
      one_div,le_inv_comm₀ (by positivity) a]
  rw [Measure.real,heavyLaw,Measure.map_apply heavy_meas (Set.to_countable _).measurableSet,
    measure_congr e]
  exact coin _ (by positivity) ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

theorem heavy_power : ReciprocalTail heavyLaw := by
  refine ⟨1/2,1,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [heavy_tail hn,div_le_div_iff₀ (by linarith) (by linarith),
    div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> linarith

open Asymptotics in
theorem infinite_mean_example :
    finiteTimes heavyLaw ∧ ¬Integrable (fun t : ℕ => (t:ℝ)) heavyLaw ∧
    noCapRisk heavyLaw =O[atTop] (fun n : ℕ => 1/√(n:ℝ)) := by
  have q := heavy_example heavyLaw heavy_power
  exact ⟨heavy_fin,q.1,(eq27 heavy_fin).mpr q.2⟩

end
end FirstBatch.V
