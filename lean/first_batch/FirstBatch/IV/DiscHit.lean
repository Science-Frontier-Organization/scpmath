import FirstBatch.IV.DiscOmission

/-! # Occupied fixed windows on the full pointer product space -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open ClockGrid Slot

variable {b n r : ℕ} {R : ℝ} {T : Finset ℕ}

/-- One witness slot per row suffices, regardless of b. -/
def discHit (hb : 0 < b) (r : ℕ) : Set (Sample b) :=
  {ω | ∃ i ∈ Ico (edge r) (edge (r+1)), edge r ≤ (ω (first hb i)).val}

lemma discHit_measurable (hb : 0 < b) (r : ℕ) : MeasurableSet (discHit hb r) := by
  have hh (i : ℕ) : MeasurableSet {ω : Sample b | edge r ≤ (ω (first hb i)).val} :=
    (show Measurable (fun ω : Sample b => ω (first hb i)) from measurable_pi_apply _)
      (Set.to_countable {j : Fin ((first hb i).1+1) | edge r ≤ j.val}).measurableSet
  rw [discHit,Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i ∈ Ico (edge r) (edge (r+1))
  · simpa only [hi,true_and] using hh i
  · simp [hi]

lemma discHit_congr (hb : 0 < b) (hr : 0 < r) (hu : edge (r+1) ≤ n)
    {x y : Sample b} (he : ∀ s ∈ slots b n, x s = y s) :
    x ∈ discHit hb r ↔ y ∈ discHit hb r := by
  simp only [discHit,Set.mem_setOf_eq]
  exact exists_congr fun i => and_congr_right fun hi => by
    rw [he _ (first_valid hb hi hu (edge_pos hr))]

lemma all_missed (hb : 0 < b) (ht : ∀ r ∈ T, 0 < r) (hu : ∀ r ∈ T, edge (r+1) ≤ n)
    {x : State b} (hx : valid n R x) (he : ∀ r ∈ T, target x ∉ discHit hb r) :
    allTests hb T x = 1 := by
  apply prod_eq_one
  intro r hr
  apply prod_eq_one
  intro i hi
  have hv := first_valid hb hi (hu r hr) (edge_pos (ht r hr))
  unfold missBlock
  apply if_pos
  rw [mem_range,← hx.target_eq hv]
  exact lt_of_not_ge (fun hn => he r hr ⟨i,hi,hn⟩)

theorem discrete_rare (hb : 0 < b) : RareEmpty (pointerLaw b) (discHit hb) := by
  intro T ht
  let n := T.sup fun r => edge (r+1)
  have hu : ∀ r ∈ T, edge (r+1) ≤ n := fun r hr => le_sup (f := fun r => edge (r+1)) hr
  obtain ⟨P,hP⟩ := exists_coupled b n 0
  let E : Set (Sample b) := {ω | ∀ r ∈ T, ω ∉ discHit hb r}
  have he (x y : Sample b) (h : ∀ s ∈ slots b n, x s = y s) : x ∈ E ↔ y ∈ E :=
    forall_congr' fun r => forall_congr' fun hr =>
      not_congr (discHit_congr hb (ht r hr) (hu r hr) h)
  have hm : MeasurableSet E :=
    finite_observable (slots b n) (fun x hx y h => (he x y h).mp hx)
  change (pointerLaw b).real E ≤ _
  rw [← integral_indicator_one hm,← pointer_integral hP (E.indicator 1)
    (fun x y h => by simp only [Set.indicator,he x y h,Pi.one_apply])]
  refine le_trans ?_ (tests_prob hP hb T ht hu)
  apply P.avg_mono
  intro x hx
  by_cases h : target x ∈ E
  · rw [Set.indicator_of_mem h,all_missed hb ht hu (hP.support x hx) h,Pi.one_apply]
  · rw [Set.indicator_of_not_mem h]
    exact allTests_nonneg _ _ _

end
end FirstBatch.IV.Windows
