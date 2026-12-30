import FirstBatch.IV.CLTFourthCell

/-! # IV (4.24) for arbitrary real times and horizons -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → Cloud} {μ v C s t u T : ℝ} {X : Ω → Trajectory}

lemma Fourth.reverse (h : Fourth P (fun ω => X ω s - X ω t) (C*(s-t)^2)) :
    Fourth P (fun ω => X ω t - X ω s) (C*(t-s)^2) := by
  have hh := h.scale (-1)
  simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_pow,one_mul,sub_sq_comm s t] using hh

lemma Fourth.concatenate (hu : Fourth P (fun ω => X ω u - X ω t) (C*(u-t)^2))
    (ht : Fourth P (fun ω => X ω t - X ω s) (C*(t-s)^2))
    (hC : 0 ≤ C) (hst : s ≤ t) (htu : t ≤ u) :
    Fourth P (fun ω => X ω u - X ω s) (8*C*(u-s)^2) := by
  refine ((hu.add ht).congr (Y := fun ω => X ω u-X ω s)
    (fun ω => sub_add_sub_cancel _ _ _)).of_le ?_
  rw [← mul_add,← mul_assoc]
  have hx := mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hst)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

lemma OnIntegers.ordered_bound (h : OnIntegers P A μ C) (hC : 0 ≤ C) (hv : 0 < v)
    (hT : 0 < T) (hs : s ∈ Grid.interval) (ht : t ∈ Grid.interval) (hst : s ≤ t) :
    Fourth P (fun ω => lineY A μ v T ω t - lineY A μ v T ω s)
      (8*(8*(C/v^2))*(t-s)^2) := by
  obtain ⟨i,hi,a⟩ := find_cell hT hs
  have hc : 0 ≤ C/v^2 := by positivity
  by_cases hcell : InCell T i t
  · exact (h.local_bound hC hv hT hi a hcell).of_le
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  obtain ⟨j,hj,b⟩ := find_cell hT ht
  have hlt : (i:ℝ)+1 < T*t :=
    lt_of_not_ge fun he => hcell ⟨a.1.trans (mul_le_mul_of_nonneg_left hst hT.le),he⟩
  have hij : i+1 ≤ j := by
    exact_mod_cast (show (i:ℝ) < j by linarith [b.2])
  have h₁ := h.local_bound hC hv hT hi a (InCell.right hT i)
  have h₂ := h.knot_bound hv hT hij hj.le
  have h₃ := h.local_bound hC hv hT hj (InCell.left hT j) b
  have h₄ := h₂.concatenate h₁ hc (a.bounds hT).2
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hT.le)
  exact (h₃.of_le (mul_le_mul_of_nonneg_right
    (show C/v^2 ≤ 8*(C/v^2) by linarith) (sq_nonneg _))).concatenate h₄ (by positivity)
      ((a.bounds hT).2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hT.le))
      (b.bounds hT).1

variable [IsProbabilityMeasure P]

/-- A uniform fourth-moment estimate for the polygonal paths in Proposition
4.1, with no lower bound on the distance between observation times. -/
theorem Process.lineY_fourth (p : Process P A volume) (g : Absolute μ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T > 0, ∀ s ∈ Grid.interval, ∀ t ∈ Grid.interval,
      Fourth P (fun ω => lineY A μ v T ω t - lineY A μ v T ω s) (K*(t-s)^2) := by
  obtain ⟨C,hC,h⟩ := p.integer_fourth g
  refine ⟨8*(8*(C/v^2)),by positivity,?_⟩
  intro T hT s hs t ht
  rcases le_total s t with hst|hts
  · exact h.ordered_bound hC g.strict.2.2 hT hs ht hst
  · exact (h.ordered_bound hC g.strict.2.2 hT ht hs hts).reverse


end
end FirstBatch.IV.Poisson
