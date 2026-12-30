import FirstBatch.IV.PPPCloud

/-! # Measurability of counts, including the exceptional configurations -/

namespace FirstBatch.IV.Poisson
open MeasureTheory Finset
open scoped Classical
noncomputable section

def countIn (D : Set Plane) (C : Cloud) : ℕ := (C.filter (fun p => p ∈ D)).card

lemma avoids_count_zero (C : Cloud) (D : Set Plane) :
    avoids C D ↔ countIn D C = 0 := by
  rw [countIn,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact ⟨fun h _ hp => h _ hp,fun h _ hp => h hp⟩

namespace PPP

def hit (D : Set Plane) (p : Plane) : ℕ := if p ∈ D then 1 else 0
def rowTally (D : Set Plane) (r : Row) : ℕ := ∑ k ∈ range r.1, hit D (r.2 k)
def tally (D : Set Plane) (N : ℕ) (ω : Sample) : ℕ :=
  ∑ n ∈ range N, rowTally D (ω n)

variable {D : Set Plane}

lemma measurable_hit (h : MeasurableSet D) : Measurable (hit D) :=
  Measurable.ite h measurable_const measurable_const

lemma measurable_rowTally (h : MeasurableSet D) : Measurable (rowTally D) := by
  exact measurable_choice measurable_fst
    (fun n (r : Row) => ∑ k ∈ range n, hit D (r.2 k))
    (fun n => Finset.measurable_sum _ (fun i _ =>
      (measurable_hit h).comp ((measurable_pi_apply i).comp measurable_snd)))

lemma measurable_tally (h : MeasurableSet D) (N : ℕ) : Measurable (tally D N) :=
  Finset.measurable_sum _ (fun n _ => (measurable_rowTally h).comp (measurable_pi_apply n))

lemma count_regular {ω : Sample} (h : regular ω) (N : ℕ) (D : Set Plane) :
    countIn D (cloud N ω) = tally D N ω := by
  rw [countIn,Finset.card_filter,cloud,if_pos h,
    Finset.sum_image (fun _ _ _ _ he => mark_injective h he),labels,
    Finset.sum_biUnion (labels_disjoint N ω)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [rowLabels,Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  rfl

lemma count_measurable (h : MeasurableSet D) (N : ℕ) :
    Measurable (fun ω => countIn D (cloud N ω)) := by
  have he : (fun ω => countIn D (cloud N ω)) =
      (fun ω => if regular ω then tally D N ω else 0) := by
    funext ω
    by_cases hω : regular ω
    · rw [if_pos hω,count_regular hω]
    · simp [cloud,hω,countIn]
  rw [he]
  exact Measurable.ite regular_meas (measurable_tally h N) measurable_const

lemma avoids_measurable (h : MeasurableSet D) (N : ℕ) :
    MeasurableSet {ω | avoids (cloud N ω) D} := by
  simp_rw [avoids_count_zero]
  exact (count_measurable h N) (measurableSet_singleton 0)

end PPP
end
end FirstBatch.IV.Poisson
