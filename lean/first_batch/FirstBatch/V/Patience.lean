import FirstBatch.V.IID
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

theorem bounded_lp {f : α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] {C : ℝ}
    (mf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound mf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2)

theorem bounded_int {f : α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] {C : ℝ}
    (mf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Integrable f μ :=
  (bounded_lp mf h).integrable one_le_two

theorem coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (volume : Measure I).real {u | (u:ℝ) ≤ p} = p := by
  have e : Subtype.val '' {u : I | (u:ℝ) ≤ p} = Set.Icc 0 p := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2.1,hu⟩
    · rintro ⟨h,g⟩
      exact ⟨⟨x,h,g.trans hp'⟩,g,rfl⟩
  rw [Measure.real,unitInterval.volume_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,e,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hp]

/-- At the null seed 0 we set K=H. Thus every path still respects the cap. -/
def patience (H : ℕ) (u : I) :=
  if (u:ℝ) = 0 then H else min H ⌊(u:ℝ)⁻¹ ^ 2⌋₊

variable {t H : ℕ}
theorem survives (ht : 0 < t) (hle : t ≤ H) (u : I) :
    t ≤ patience H u ↔ (u:ℝ) ≤ (√(t:ℝ))⁻¹ := by
  unfold patience
  split_ifs with h
  · simp [hle,h,sqrt_nonneg]
  · have p := lt_of_le_of_ne u.2.1 (Ne.symm h)
    have q : 0 < √(t:ℝ) := by positivity
    rw [le_min_iff,and_iff_right hle,Nat.le_floor_iff (sq_nonneg _),
      le_inv_comm₀ p q,Real.sqrt_le_iff,and_iff_right (by positivity : 0 ≤ (u:ℝ)⁻¹)]

theorem patience_le (H) (u : I) : patience H u ≤ H := by
  unfold patience
  split_ifs <;> simp

theorem patience_pos (h : 0 < H) (u : I) : 1 ≤ patience H u := by
  rw [survives (by decide) h]
  simpa using u.2.2

@[fun_prop] theorem meas_patience (H : ℕ) : Measurable (patience H) := by
  have s (t : ℕ) : MeasurableSet {u | t ≤ patience H u} := by
    by_cases ht : t=0
    · simp [ht]
    by_cases hh : t ≤ H
    · simp only [survives (by omega : 0 < t) hh]
      exact measurableSet_le measurable_subtype_coe measurable_const
    · have e : {u | t ≤ patience H u} = ∅ :=
        Set.eq_empty_iff_forall_not_mem.mpr fun u h => hh (le_trans h (patience_le H u))
      simp [e]
  apply measurable_to_countable'
  intro t
  have e : patience H ⁻¹' {t} =
      {u | t ≤ patience H u} \ {u | t+1 ≤ patience H u} := by
    ext u
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_diff,Set.mem_setOf_eq]
    omega
  rw [e]
  exact (s _).diff (s _)

theorem survival_prob (ht : 0 < t) (hle : t ≤ H) :
    (volume : Measure I).real {u | t ≤ patience H u} = (√(t:ℝ))⁻¹ := by
  simp only [survives ht hle]
  exact coin _ (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (by exact_mod_cast show 1 ≤ t from ht)))

theorem patience_integral (ht : 0 < t) (hle : t ≤ H) (z : ℝ) :
    (∫ u : I, if t ≤ patience H u then z else 0) = (√(t:ℝ))⁻¹ * z := by
  have ms : MeasurableSet {u | t ≤ patience H u} :=
    measurableSet_le measurable_const (meas_patience H)
  rw [← survival_prob ht hle]
  simpa [Set.indicator,smul_eq_mul] using integral_indicator_const (μ:=volume) z ms

theorem patience_atom (ht : 0 < t) (hle : t < H) :
    (volume : Measure I).real {u | patience H u = t} =
      (√(t:ℝ))⁻¹ - (√((t:ℝ)+1))⁻¹ := by
  have e : {u | patience H u = t} = {u | t ≤ patience H u} \ {u | t+1 ≤ patience H u} := by
    ext u
    simp only [Set.mem_diff,Set.mem_setOf_eq]
    omega
  have m : MeasurableSet {u | t+1 ≤ patience H u} :=
    measurableSet_le measurable_const (meas_patience H)
  have sub : {u | t+1 ≤ patience H u} ⊆ {u | t ≤ patience H u} := fun u h =>
    (Nat.le_succ t).trans h
  rw [e,measureReal_diff sub m,survival_prob ht hle.le,survival_prob (by omega) hle]
  simp

end
end FirstBatch.V
