import FirstBatch.IV.WholeWindows

/-! # A simultaneous lower tail bound for occupied windows -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} {b n i d : ℕ} {R : ℝ}

lemma occupied_measurable (hm : ∀ r, MeasurableSet (E r)) (J : Finset ℕ) :
    Measurable (fun ω => (occupied E ω J).card) := by
  have he : (fun ω => (occupied E ω J).card) =
      fun ω => ∑ r ∈ J, if ω ∈ E r then (1:ℕ) else 0 := by
    funext ω
    simp [occupied,← sum_filter]
  rw [he]
  exact Finset.measurable_sum _ fun r _ => Measurable.ite (hm r) measurable_const measurable_const

lemma enough_measurable (hm : ∀ r, MeasurableSet (E r)) (b n : ℕ) (R : ℝ) :
    MeasurableSet (enough E b n R) := by
  rw [enough,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ≤ n
  · simp only [hi,true_implies]
    exact (occupied_measurable hm _)
      (Set.to_countable (Set.Ici (depth b R))).measurableSet
  · simp [hi]

variable [IsProbabilityMeasure P]

/-- If fewer than d of 4d windows are occupied, at least 3d are empty.
Summing over all subcollections already gives an exponential bound. -/
lemma RareEmpty.sparse (h : RareEmpty P E) {J : Finset ℕ}
    (hj : ∀ r ∈ J, 0 < r) (hc : J.card = 4*d) :
    P.real {ω | (occupied E ω J).card < d} ≤ (1/4:ℝ)^d := by
  let bad (T : Finset ℕ) : Set Ω := if 3*d ≤ T.card then {ω | ∀ r ∈ T, ω ∉ E r} else ∅
  have hs : {ω | (occupied E ω J).card < d} ⊆ ⋃ T ∈ J.powerset, bad T := by
    intro ω hω
    change (occupied E ω J).card < d at hω
    let T := J \ occupied E ω J
    have ht : 3*d ≤ T.card := by
      rw [show T = _ from rfl,card_sdiff (show occupied E ω J ⊆ J from filter_subset _ _)]
      omega
    refine Set.mem_iUnion₂.mpr ⟨T,mem_powerset.mpr sdiff_subset,?_⟩
    rw [show bad T = _ from if_pos ht]
    intro r hr he
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,he⟩)
  have hu (T : Finset ℕ) (ht : T ∈ J.powerset) : P.real (bad T) ≤ (1/4:ℝ)^(3*d) := by
    unfold bad
    split
    · rename_i hh
      exact (h T (fun r hr => hj r (mem_powerset.mp ht hr))).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
    · rw [measureReal_empty]
      positivity
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,hc,Nat.cast_pow,Nat.cast_ofNat,pow_mul,pow_mul,
    ← mul_pow]
  norm_num

lemma RareEmpty.failure (h : RareEmpty P E) (hb : 0 < b) (n : ℕ) (R : ℝ) :
    P.real (enough E b n R)ᶜ ≤ ((n:ℝ)+1)*(1/4)^depth b R := by
  let bad (i : ℕ) := {ω | (occupied E ω (run b i R)).card < depth b R}
  have hs : (enough E b n R)ᶜ ⊆ ⋃ i ∈ range (n+1), bad i := by
    intro ω hω
    simp only [enough,Set.mem_compl_iff,Set.mem_setOf_eq] at hω
    push_neg at hω
    obtain ⟨i,hi,he⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),he⟩
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun i _ => h.sparse (fun _ hr => run_positive hb hr)
    (run_size b i R)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]

lemma depth_decay (hb : 0 < b) (hR : 16*height b ≤ R) :
    (1/4:ℝ)^depth b R ≤ Real.exp (-(R/(32*height b))) := by
  have h : (1/4:ℝ) ≤ Real.exp (-(1/2)) := by linarith [Real.add_one_le_exp (-(1/2))]
  refine (pow_le_pow_left₀ (by norm_num) h (depth b R)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := height_pos hb
  have he : R / (32*height b) = (R / (16*height b))/2 := by rw [div_div]; ring_nf
  rw [he]
  linarith [depth_lower hb hR]

end
end FirstBatch.IV.Windows
