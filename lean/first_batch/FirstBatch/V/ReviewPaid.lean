import FirstBatch.V.Transcript

/-! # Equations (3.7), (3.8), and the two limits in Appendix A.1 -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Classical
noncomputable section

lemma eq37 {b : ℝ} (hb : 0 < b) {t : ℕ} (ht : 0 < t) :
    (costProfile b).bias t ^ 2 ≤ (1/32:ℝ)^2 * t / b := by
  change (weight b t / 32)^2 ≤ _
  rw [div_pow]
  exact (div_le_div_of_nonneg_right (weight_sq hb ht) (by positivity)).trans_eq (by ring)

namespace Purchase
variable {D : Cap} {f : Path → ℝ} (p : Purchase D f) {B : ℝ}

/-- Every revealed case contributes its cost once, independently of the
number or order of pauses. A nonterminating exceptional path is set to zero. -/
def terminalFee (w : Path) : ℝ :=
  if h : (p.seen w).Finite then ∑ i ∈ h.toFinset, (time w i:ℝ) else 0

lemma measurable_fee (n : ℕ) : Measurable (p.fee n) := by
  unfold fee
  simp_rw [sum_filter]
  apply Finset.measurable_sum
  intro i _
  have m : Measurable (fun w : Path => time w i) := (measurable_pi_apply i).fst.fst
  exact Measurable.ite (p.inspect i) ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp m)
    measurable_const

lemma fee_eventual (w : Path) (h : (p.seen w).Finite) :
    ∀ᶠ n in atTop, p.fee n w = p.terminalFee w := by
  obtain ⟨n₀,h₀⟩ := exists_nat_subset_range h.toFinset
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have he : (range n).filter (fun i => i ∈ p.seen w) = h.toFinset := by
    ext i
    rw [mem_filter,h.mem_toFinset]
    exact and_iff_right_of_imp (fun hi => range_mono hn (h₀ (h.mem_toFinset.mpr hi)))
  rw [fee,he,terminalFee,dif_pos h]

theorem eq38 {P : Measure Case} [IsProbabilityMeasure P] (h : p.Expected P B) :
    Integrable p.terminalFee (dataLaw P) ∧
    (∫ w, p.terminalFee w ∂dataLaw P) ≤ B ∧
    Tendsto (fun n => ∫ w, p.fee n w ∂dataLaw P) atTop
      (𝓝 (∫ w, p.terminalFee w ∂dataLaw P)) := by
  obtain ⟨T,hT,hB,hw⟩ := h
  have hh : ∀ᵐ w ∂dataLaw P, Tendsto (fun n => p.fee n w) atTop (𝓝 (p.terminalFee w)) := by
    filter_upwards [hw] with w h
    exact tendsto_const_nhds.congr' ((p.fee_eventual w h.1).mono fun _ he => he.symm)
  have hm n := (p.measurable_fee n).aestronglyMeasurable (μ := dataLaw P)
  have hv : ∀ᵐ w ∂dataLaw P, p.terminalFee w ≤ T w := by
    filter_upwards [hw] with w h
    obtain ⟨n,he⟩ := (p.fee_eventual w h.1).exists
    rw [← he]
    exact h.2 n
  have hi : Integrable p.terminalFee (dataLaw P) := by
    refine hT.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hh) ?_
    filter_upwards [hv] with w h
    rw [Real.norm_of_nonneg]
    · exact h
    · unfold terminalFee
      split_ifs <;> positivity
  refine ⟨hi,(integral_mono_ae hi hT hv).trans hB,
    tendsto_integral_of_dominated_convergence T hm hT ?_ hh⟩
  intro n
  filter_upwards [hw] with w h
  rw [Real.norm_of_nonneg]
  · exact h.2 n
  · unfold fee
    positivity

variable (F : Measure ℕ) [IsProbabilityMeasure F] (b : ℝ)

lemma earlier_expected {g : Path → ℝ} {q : Purchase D g}
    (h : p.Expected (positive F b) B)
    (sub : ∀ᵐ w ∂dataLaw (positive F b), q.seen w ⊆ p.seen w) : q.Expected (positive F b) B := by
  obtain ⟨T,ht,hb,hw⟩ := h
  refine ⟨T,ht,hb,?_⟩
  filter_upwards [hw,sub] with w h e
  refine ⟨h.1.subset e,fun n => le_trans ?_ (h.2 n)⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h₁,e h₂⟩

/-- A paid prefix is represented by the first reveals acquired by that
time and the common costs and seeds. The terminal set need not be bounded
in size, nor need those indices have a deterministic bound. -/
theorem eqA1_expected {g : ℕ → Path → ℝ} (q : ∀ n, Purchase D (g n))
    (h : p.Expected (positive F b) B)
    (sub : ∀ n, ∀ᵐ w ∂dataLaw (positive F b), (q n).seen w ⊆ p.seen w)
    (reach : ∀ᵐ w ∂dataLaw (positive F b), ∀ i ∈ p.seen w, ∀ᶠ n in atTop, i ∈ (q n).seen w) :
    (∀ n, ((q n).selected F b).relEntropy ≤
      16 * (∫ w, ((q n).selected F b).tally (squaredBias b) w ∂dataLaw (positive F b))) ∧
    Tendsto (fun n => ((q n).selected F b).relEntropy) atTop (𝓝 (p.selected F b).relEntropy) ∧
    Tendsto (fun n => ∫ w, ((q n).selected F b).tally (squaredBias b) w
      ∂dataLaw (positive F b)) atTop
      (𝓝 (∫ w, (p.selected F b).tally (squaredBias b) w ∂dataLaw (positive F b))) := by
  have hq n := p.earlier_expected F b (q := q n) h (sub n)
  have hs := p.stops F b h
  let s := p.selected F b
  let r := fun n => (q n).selected F b
  refine ⟨fun n => (q n).eq36 F b (hq n),s.entropy_limit hs (signals_nonneg F b) r sub reach,?_⟩
  have ht := (s.tally_convergence hs (bias_test b)).1
  have hu (n) := ((r n).tally_convergence ((q n).stops F b (hq n)) (bias_test b)).1
  obtain ⟨_,_,_,hw⟩ := h
  refine tendsto_integral_of_dominated_convergence (s.tally (squaredBias b))
    (fun n => (hu n).aestronglyMeasurable) ht ?_ ?_
  · intro n
    filter_upwards [hw,sub n] with w h e
    change ‖(r n).tally (squaredBias b) w‖ ≤ _
    rw [Real.norm_of_nonneg ((r n).tally_nonneg (f := squaredBias b) (fun _ => sq_nonneg _) w)]
    have hn : (s.seen w).Finite := h.1
    have en : (r n).seen w ⊆ s.seen w := e
    change (r n).tally (squaredBias b) w ≤ _
    rw [Selection.tally,Selection.tally,dif_pos hn,dif_pos (hn.subset en)]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
      hn.mem_toFinset.mpr (en ((hn.subset en).mem_toFinset.mp hi))) (fun _ _ _ => sq_nonneg _)
  · filter_upwards [hw,reach,ae_all_iff.mpr sub] with w h m e
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.1.eventually_all.mpr m] with n hn
    have hk : (r n).seen w = s.seen w := Set.Subset.antisymm (e n) (fun i hi => hn i hi)
    change s.tally (squaredBias b) w = (r n).tally (squaredBias b) w
    simp only [Selection.tally,hk]

end Purchase
end
end FirstBatch.V
