import FirstBatch.V.Selection

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}
namespace Selection
variable (s : Selection d) {f : (ℕ → α) → ℝ}

theorem cover_sum (n : ℕ) (g : (ℕ → α) → ℝ) (w : ℕ → α) :
    (s.covered n).indicator g w =
      ∑ t ∈ (range n).powerset, (s.cell t).indicator g w := by
  by_cases h : w ∈ s.covered n
  · have hv : (s.seen w).Finite := (range n).finite_toSet.subset h
    let t := hv.toFinset
    have e : s.seen w = ↑t := hv.coe_toFinset.symm
    have ht : t ∈ (range n).powerset :=
      mem_powerset.mpr (fun i hi => h (by rw [e]; exact hi))
    rw [Set.indicator_of_mem h,sum_eq_single_of_mem t ht]
    · rw [Set.indicator_of_mem (show w ∈ s.cell t from e)]
    · intro b _ ne
      apply Set.indicator_of_not_mem
      exact fun hb => ne (coe_injective ((show s.seen w = ↑b from hb).symm.trans e))
  · rw [Set.indicator_of_not_mem h]
    symm
    apply sum_eq_zero
    intro t ht
    apply Set.indicator_of_not_mem
    intro hw
    apply h
    change s.seen w ⊆ _
    rw [show s.seen w = ↑t from hw]
    exact coe_subset.mpr (mem_powerset.mp ht)

variable [IsProbabilityMeasure μ]

theorem sum_center (n : ℕ) :
    (∫ w, s.sum d.L n w ∂iid μ) = ∫ w, s.sum d.K n w ∂iid μ := by
  have it (i : ℕ) {L : α → ℝ} (t : Test L) :=
    ((t.comp (measurable_pi_apply i)).on_set (s.meas i)).int (iid μ)
  unfold sum
  rw [integral_finset_sum _ (fun i _ => it i d.testL),
    integral_finset_sum _ (fun i _ => it i d.testK)]
  apply sum_congr rfl
  intro i _
  have p := Test.prob (s.meas i)
  have h (w : ℕ → α) :
      {w | i ∈ s.seen w}.indicator (fun _ => (1:ℝ)) (d.one i w) =
      {w | i ∈ s.seen w}.indicator (fun _ => (1:ℝ)) w := by
    simp only [Set.indicator,Set.mem_setOf_eq,s.invariance]
  simpa [Set.indicator,ite_mul] using d.center_one i p h

theorem cell_change {n : ℕ} (t : Finset ℕ) (ht : t ⊆ range n) (p : Test f) (rf : s.Reads f) :
    (∫ w, (s.cell t).indicator (fun v => exp (-s.sum d.L n v) * f v) w ∂iid μ) =
      ∫ w, (s.cell t).indicator f (d.all w) ∂iid μ := by
  have e (w : ℕ → α) :
      (s.cell t).indicator (fun v => exp (-s.sum d.L n v) * f v) w =
        exp (-(∑ i ∈ t, d.L (w i))) * (s.cell t).indicator f w := by
    by_cases g : w ∈ s.cell t
    · rw [Set.indicator_of_mem g,Set.indicator_of_mem g,s.on_cell ht g]
    · rw [Set.indicator_of_not_mem g,Set.indicator_of_not_mem g,mul_zero]
  simp only [e]
  rw [d.change_many _ (p.on_set (s.meas_cell t))]
  simp only [s.agree t _ rf]

/-- Exact likelihood on the part of the sample space where no index ≥ n
was revealed.  Unlike a deterministic bound on the number of actions,
this truncation still works with arbitrary adaptive indices. -/
theorem cover_change (n : ℕ) (p : Test f) (rf : s.Reads f) :
    (∫ w, (s.covered n).indicator (fun v => exp (-s.sum d.L n v) * f v) w ∂iid μ) =
      ∫ w, (s.covered n).indicator f (d.all w) ∂iid μ := by
  have g := (s.test_sum d.testL n).neg.exponential.mul p
  simp only [s.cover_sum]
  rw [integral_finset_sum _ (fun i _ => (g.on_set (s.meas_cell i)).int _),
      integral_finset_sum _ (fun i _ => ((p.on_set (s.meas_cell i)).comp d.meas_all).int _)]
  exact sum_congr rfl fun t ht => s.cell_change t (mem_powerset.mp ht) p rf

def tailTerm (f : (ℕ → α) → ℝ) (n : ℕ) :=
  (s.covered n)ᶜ.indicator (fun w => 1 + f w - s.sum d.L n w)

theorem finite_account (n : ℕ) (p : Test f) (rf : s.Reads f) :
    1 + (∫ w, f w ∂iid μ) - (∫ w, s.sum d.K n w ∂iid μ) ≤
      (∫ w, exp (f (d.all w)) ∂iid μ) + ∫ w, s.tailTerm f n w ∂iid μ := by
  let g (w) := 1 + f w - s.sum d.L n w
  let v (w) := exp (-s.sum d.L n w) * exp (f w)
  have t := ((Test.const 1).add p).sub (s.test_sum d.testL n)
  have a := (s.test_sum d.testL n).neg.exponential.mul p.exponential
  have ms := s.meas_covered n
  have b : (∫ w, (s.covered n).indicator g w ∂iid μ) ≤
      ∫ w, (s.covered n).indicator v w ∂iid μ := by
    apply integral_mono ((t.on_set ms).int _) ((a.on_set ms).int _)
    intro w
    by_cases e : w ∈ s.covered n
    · rw [Set.indicator_of_mem e,Set.indicator_of_mem e]
      rw [←exp_add]
      linarith [Real.add_one_le_exp (-s.sum d.L n w + f w)]
    · rw [Set.indicator_of_not_mem e,Set.indicator_of_not_mem e]
  have r : s.Reads (fun w => exp (f w)) :=
    fun w v h e => congrArg exp (rf w v h e)
  unfold v at b
  rw [s.cover_change n p.exponential r] at b
  have q : (∫ w, (s.covered n).indicator (fun w => exp (f w)) (d.all w) ∂iid μ) ≤
      ∫ w, exp (f (d.all w)) ∂iid μ := by
    apply integral_mono (((p.exponential.on_set ms).comp d.meas_all).int _)
      ((p.exponential.comp d.meas_all).int _)
    intro w
    dsimp only
    by_cases h : d.all w ∈ s.covered n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_not_mem h]
      exact (exp_pos _).le
  have e : (∫ w, g w ∂iid μ) = (∫ w, (s.covered n).indicator g w ∂iid μ) +
      ∫ w, s.tailTerm f n w ∂iid μ := by
    rw [tailTerm,←integral_add ((t.on_set ms).int _) ((t.on_set ms.compl).int _)]
    exact integral_congr_ae (Eventually.of_forall (fun w => by
      by_cases h : w ∈ s.covered n <;> simp [g, Set.indicator,h]))
  have k := e.le.trans (add_le_add (b.trans q) le_rfl)
  unfold g at k
  rw [integral_sub (((Test.const 1).add p).int _) ((s.test_sum d.testL n).int _),
    integral_add (integrable_const _) (p.int _),s.sum_center] at k
  simpa using k

end Selection

end
end FirstBatch.V
