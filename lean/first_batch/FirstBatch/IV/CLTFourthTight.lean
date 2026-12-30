import FirstBatch.IV.CLTFourthProbability
import FirstBatch.IV.CLTFourthCompact
import Mathlib.MeasureTheory.Measure.Tight

/-! # IV §4.3. Tightness of all interpolated laws on C[0,1]

For each dyadic mesh, use the fourth moment of every increment and sum
over that mesh. The resulting geometric tail is uniform in the horizon. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

namespace Tight
open Wiener

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Trajectory} {K M : ℝ}

def bad (X : Ω → Trajectory) (M : ℝ) (n : ℕ) : Set Ω :=
  ⋃ k ∈ range (2^n), {ω |
    M * decay^n ≤ |X ω (((k:ℝ)+1)*mesh n) - X ω (k*mesh n)|}

def Control (P : Measure Ω) (X : Ω → Trajectory) (K : ℝ) : Prop :=
  ∀ s ∈ Grid.interval, ∀ t ∈ Grid.interval,
      Fourth P (fun ω => X ω t - X ω s) (K*(t-s)^2)

lemma bad_bound (hc : Control P X K) (hM : 0 < M) (n : ℕ) :
    P.real (bad X M n) ≤ K/M^4 * ratio^n := by
  have hu (k : ℕ) (hk : k ∈ range (2^n)) :
      P.real {ω | M*decay^n ≤ |X ω (((k:ℝ)+1)*mesh n) - X ω (k*mesh n)|} ≤
        K*mesh n^2/(M*decay^n)^4 := by
    have ha := mem_range.mp hk
    have ht : ((k:ℝ)+1)*mesh n ∈ Grid.interval := by
      simpa only [time,Nat.cast_add,Nat.cast_one] using (time n (k+1) ha).property
    have hb := (hc _ (time n k ha.le).property _ ht).markov
      (mul_pos hM (pow_pos decay_pos n))
    simp only [time,add_mul,one_mul,add_sub_cancel_left] at hb
    rwa [add_mul,one_mul]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hu).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ratio,mesh,mul_pow M,mul_pow (2:ℝ),div_pow ((1/2:ℝ)^2) (decay^4) n,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  rw [Nat.mul_comm 2 n,Nat.mul_comm 4 n]
  ring

omit [MeasurableSpace Ω] in
lemma good_mem (h₀ : ∀ ω, X ω 0 = 0) (hc : ∀ ω, ContinuousOn (X ω) Grid.interval)
    {ω : Ω} (hh : ω ∉ ⋃ n, bad X M n) :
    pack (X ω) ∈ tube M := by
  constructor
  · rw [pack_apply (hc ω)]
    exact h₀ ω
  intro n k hk
  rw [pack_apply (hc ω),pack_apply (hc ω)]
  simp only [time,Nat.cast_add,Nat.cast_one]
  exact le_of_not_ge fun ht => hh (Set.mem_iUnion.mpr
    ⟨n,Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr hk,ht⟩⟩)

theorem compact_escape (h₀ : ∀ ω, X ω 0 = 0)
    (hc : ∀ ω, ContinuousOn (X ω) Grid.interval)
    (hm : ∀ t ∈ Grid.interval, AEMeasurable (fun ω => X ω t) P)
    (hK : 0 ≤ K) (hn : Control P X K) (hM : 0 < M) :
    P.map (fun ω => pack (X ω)) (closure (tube M))ᶜ ≤
      ENNReal.ofReal ((K/M^4) * (1-ratio)⁻¹) := by
  rw [Measure.map_apply_of_aemeasurable (pack_aemeasurable (ae_of_all P hc) hm)
    isClosed_closure.measurableSet.compl]
  have hs := (hasSum_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left (K/M^4)
  calc
    _ ≤ P (⋃ n, bad X M n) := by
      apply measure_mono
      intro ω hω
      by_contra h
      exact hω (subset_closure (good_mem h₀ hc h))
    _ ≤ ∑' n, P (bad X M n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal ((K/M^4) * ratio^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (bad_bound hn hM n))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n =>
        mul_nonneg (by positivity) (pow_nonneg ratio_pos.le n)) hs.summable,hs.tsum_eq]

lemma threshold (K : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal ((K/M^4) * (1-ratio)⁻¹) ≤ ε := by
  have hh : Tendsto (fun M : ℝ => (K/M^4)*(1-ratio)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := K)
      (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0))).mul_const (1-ratio)⁻¹
  have he := ENNReal.tendsto_ofReal hh
  rw [ENNReal.ofReal_zero] at he
  exact ((eventually_gt_atTop 0).and (ENNReal.tendsto_nhds_zero.mp he ε hε)).exists

end Tight

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v : ℝ}

/-- Tightness also holds jointly over all positive real horizons. -/
theorem Process.lineY_tight (p : Process P A volume) (g : Absolute μ v) :
    IsTightMeasureSet {ν : Measure PathSpace |
      ∃ T > 0, ν = P.map (fun ω => pack (lineY A μ v T ω))} := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,h⟩ := p.lineY_fourth g
  obtain ⟨M,hM,hb⟩ := Tight.threshold K ε hε
  refine ⟨_,Tight.compact_tube hM.le,?_⟩
  rintro ν ⟨T,hT,rfl⟩
  refine (Tight.compact_escape ?_ (fun ω => (continuous_lineY ..).continuousOn)
    (fun t _ => p.lineY_coord ..) hK (h T hT) hM).trans hb
  intro ω
  simpa only [Nat.cast_zero,zero_div,Y_zero] using
    lineY_knot A μ g.strict.2.2 hT ω (Nat.zero_le _)


end
end FirstBatch.IV.Poisson
