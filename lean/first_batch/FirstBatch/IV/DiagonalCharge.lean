import FirstBatch.IV.WindowMass

/-! # Equation (5.7) and deletion after any earlier long-interval removals -/

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n m i j k : ℕ} {ω : Ω}

def diagonal (b : ℕ) (x : Plane) := ∃ i, inCell b i x.1 ∧ inCell b i x.2

def diagPiece (b i : ℕ) := wedge (clock b i) (clock b (i+1))

def diagRegion (b n : ℕ) := ⋃ i ∈ range (n+1), diagPiece b i

def diagCost (A : ℕ → Ω → Cloud) (b n : ℕ) (ω : Ω) : ℝ :=
  countIn (diagRegion b n) (A (horizon b n) ω)

lemma diag_nonneg (A : ℕ → Ω → Cloud) (b n : ℕ) (ω) : 0 ≤ diagCost A b n ω :=
  Nat.cast_nonneg _

lemma diag_disjoint (b : ℕ) (h : i < j) : Disjoint (diagPiece b i) (diagPiece b j) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    not_lt_of_ge (hx.2.2.trans ((clock_mono b h).trans hy.1)) hy.2.1

lemma diag_measurable (b n : ℕ) : MeasurableSet (diagRegion b n) :=
  MeasurableSet.biUnion (countable_toSet _) (fun _ _ => wedge_measurable _ _)

lemma diag_valid (b n : ℕ) : diagRegion b n ⊆ triangle (horizon b n) := by
  apply Set.iUnion₂_subset
  intro i hi
  apply wedge_subset (clock_nonneg _ _)
  exact (clock_mono b (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_lt
    (by linarith [horizon_ge b n])

lemma diag_area (b n : ℕ) :
    volume.real (diagRegion b n) = ∑ i ∈ range (n+1), width b i ^ 2 / 2 := by
  have hd : Set.PairwiseDisjoint (↑(range (n+1))) (diagPiece b) := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact diag_disjoint _ h
    · exact (diag_disjoint _ h).symm
  have he (i : ℕ) : volume (diagPiece b i) = ENNReal.ofReal (width b i ^ 2 / 2) :=
    wedge_area (clock_mono b (Nat.le_succ i))
  rw [Measure.real,diagRegion,measure_biUnion_finset hd (fun _ _ => wedge_measurable ..)]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.toReal_ofReal (sum_nonneg fun _ _ => by positivity)]

lemma diag_subset {S D : Cloud} (hc : coherent A ω) (hb : 0 < b) (hm : m ≤ n)
    (hs : S ⊆ cloudPrefix A b m ω) (hd : D ⊆ S) (hx : ∀ x ∈ D, diagonal b x) :
    D ⊆ (A (horizon b n) ω).filter fun x => x ∈ diagRegion b n := by
  intro x h
  have hy := (cloudPrefix_mono hc b hm) (hs (hd h))
  obtain ⟨ha,_,hp,ht⟩ := mem_filter.mp hy
  obtain ⟨i,hi,hj⟩ := hx x h
  have hu := (clock_strict hb).lt_iff_lt.mp (hi.1.trans_lt (hp.trans_le ht))
  exact mem_filter.mpr ⟨ha,Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hu,hi.1,hp,hj.2.le⟩⟩

lemma diagonal_loss {S D : Cloud} (hc : coherent A ω) (hb : 0 < b) (hm : m ≤ n)
    (hs : S ⊆ cloudPrefix A b m ω) (hd : D ⊆ S) (hx : ∀ x ∈ D, diagonal b x) :
    loss pairwiseFit S D ≤ diagCost A b n ω :=
  (loss_le fit_symm hd).trans
    (Nat.cast_le.mpr (card_le_card (diag_subset hc hb hm hs hd hx)))

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma diagCost_measurable (p : Process P A volume) (b n : ℕ) :
    Measurable (diagCost A b n) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (p.count_measurable (diag_measurable b n) (diag_valid b n))

variable [IsProbabilityMeasure P]

theorem equation57 (p : Process P A volume) (hb : 0 < b) (n : ℕ) :
    (∫ ω, diagCost A b n ω ∂P) = ∑ i ∈ range (n+1), width b i ^ 2 / 2 ∧
    (∫ ω, diagCost A b n ω ∂P) ≤ 2*(b:ℝ) + b/2 * (1 + Real.log (n+1)) := by
  have he := (p.count_mean intensity_volume (diag_measurable b n) (diag_valid b n)).2
  rw [diag_area] at he
  exact ⟨he,he.trans_le (diagonal_total_le hb n)⟩

lemma diag_upper (hb : 0 < b) :
    Bound logScale 1 (fun n => 1+volume.real (diagRegion b n)) := by
  have h := ((Bound.const logScale 1 zero_le_one).add
    ((Bound.const logScale 1 (by positivity : 0 ≤ 2*(b:ℝ))).add
      (logSize_bound.left (by positivity : 0 ≤ (b:ℝ)/2))))
  exact h.of_le (fun _ => add_nonneg zero_le_one measureReal_nonneg)
    (fun n => add_le_add le_rfl ((diag_area b n).trans_le (diagonal_total_le hb n)))

theorem diag_lp (h : Process P A volume) (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (diagCost A b n) (ENNReal.ofReal p) P ∧
      eLpNorm (diagCost A b n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * ell n) := by
  let k := ⌈p⌉₊
  obtain ⟨C,hC,hc⟩ := ((diag_upper hb).pow k).left (PPP.momentConst_nonneg k)
  refine ⟨C^((k:ℝ)⁻¹),Real.rpow_nonneg hC _,fun n => ?_⟩
  have hi := count_moment h (diag_measurable b n) (diag_valid b n) k
  have hu := hi.2.trans (hc n).2
  rw [one_mul] at hu
  exact real_lp_of_nat (diagCost_measurable h b n).aemeasurable (diag_nonneg _ _ _)
    hp (Nat.le_ceil p) (ell_pos n).le hC hi.1 hu

end
end FirstBatch.IV.Windows
