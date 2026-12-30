import FirstBatch.IV.PPPMatchDistance
import FirstBatch.IV.PPPMatchProcess

/-! # The two discrepancies bound the actual cell-count mismatch

On the common space the matched process is homogeneous on the entire
upper triangle, and the discrete history has its original law. Here the
same samples are used to compare every admissible rectangle. -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset Discrepancy
open scoped Classical
noncomputable section

variable {b : ℕ}

lemma original_mismatch_le (hb : 0 < b) (n : ℕ) (ω : Joint)
    (hg : ∀ s : ℕ × Fin b, good b (s.1+1) (Discrepancy.cutoff n) (ω.1 (index s))) :
    ∑ r ∈ pairs b n (Discrepancy.cutoff n),
      |(dCount (ptr b ω) n r : ℝ) - (items (original b n) (box b r.1 r.2) ω.1 : ℝ)| ≤
        cost₁ b n ω := by
  let term := fun (s : ℕ × Fin b) (r : ℕ × ℕ) =>
    oneAt (s.1+1,(ptr b ω s).val) r - part b (ω.1 (index s)) r
  calc
    _ ≤ ∑ r ∈ pairs b n (Discrepancy.cutoff n),
          ∑ s ∈ FirstBatch.IV.slots b n, |term s r| := by
      refine sum_le_sum fun r _ => ?_
      rw [dCount_sum,original_sum,← sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm,cost₁_sum]
      refine sum_le_sum fun s hs => ?_
      have h : s.1+1 ∈ Icc 1 n := by
        rcases s with ⟨i,j⟩
        rw [FirstBatch.IV.mem_slots] at hs
        exact mem_Icc.mpr ⟨Nat.succ_pos i,hs⟩
      unfold term
      rw [ptr_eq (hg s)]
      exact slot_distance hb h (hg s)

/-- One almost-sure inequality for the full set of short cell pairs. -/
theorem mismatch_le (hb : 0 < b) (n : ℕ) :
    ∀ᵐ ω ∂joint b n,
      mismatch (ptr b ω) (cloud b n (ClockGrid.horizon b n) ω) n (Discrepancy.cutoff n) ≤
        cost₁ b n ω + cost₂ b n ω := by
  filter_upwards [all_good hb n,(first_law b n).quasiMeasurePreserving.ae
    (simple_ae hb n (Discrepancy.cutoff n))] with ω hg hs
  refine le_trans ?_ (add_le_add (original_mismatch_le hb n ω hg) (added_cost hb n ω))
  rw [mismatch,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [count_cloud hs (box_subset_region hr),superposition,Nat.cast_add,← sub_sub]
  exact (abs_sub _ _).trans_eq (congrArg (_ + ·) (abs_of_nonneg (Nat.cast_nonneg _)))

end
end FirstBatch.IV.Poisson.Marked
