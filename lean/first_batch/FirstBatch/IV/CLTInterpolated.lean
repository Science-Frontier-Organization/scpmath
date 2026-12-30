import FirstBatch.IV.CLTLine

/-! # IV Proposition 4.1. Interpolating without changing the limiting law -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


lemma convex_error {a b x c ε : ℝ} (ha : |a-x| < ε) (hb : |b-x| < ε) (hc : 0 ≤ c)
    (hc' : c ≤ 1) : |(1-c)*a + c*b - x| < ε := by
  let r := max |a-x| |b-x|
  have he : (1-c)*a + c*b - x = (1-c)*(a-x) + c*(b-x) := by ring
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc'),abs_of_nonneg hc]
  calc
    _ ≤ (1-c)*r+c*r :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hc'))
        (mul_le_mul_of_nonneg_left (le_max_right ..) hc)
    _ = r := by ring
    _ < ε := max_lt ha hb

lemma interpolate_close {f : Trajectory} (hf : ContinuousOn f interval) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ g, NearOn interval g f (ε/2) →
      NearOn interval (interpolate d g) f ε := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hδ,q⟩ := Metric.uniformContinuousOn_iff.mp h (ε/2) (half_pos he)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with d hd hmesh
  intro g hgf t ht
  obtain ⟨i,hi⟩ := covered hd ht
  have hl := hi.1
  have hr := hi.2
  obtain ⟨a,b,c⟩ := uniform_inside d i
  have gap : rightTime d i - leftTime d i < δ := (knot_gap i).trans_lt hmesh
  have bound (s : ℝ) (hs : s ∈ interval) (h' : dist s t < δ) : |g s-f t| < ε := by
    have h₁ := q s hs t ht h'
    rw [Real.dist_eq] at h₁
    exact (abs_sub_le _ (f s) _).trans_lt ((add_lt_add (hgf _ hs) h₁).trans_eq (add_halves _))
  have e := cell_bounds hi
  rw [interpolate_cell g hi]
  refine convex_error (bound _ ⟨a,b.le.trans c⟩ ?_) (bound _ ⟨a.trans b.le,c⟩ ?_)
    (sub_nonneg.mpr e.1) (by linarith [e.2])
  · rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : Ω → Trajectory} {μ v : ℝ} {N M : ℕ → ℕ}

def linearPath (μ v : ℝ) (M n : ℕ) (S : Config) := interpolate n (unitPath μ v M n S)

lemma linear_continuous (μ v : ℝ) (M n : ℕ) (S : Config) : Continuous (linearPath μ v M n S) :=
  continuous_interpolate ..

lemma linear_knot {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (μ v : ℝ) (M : ℕ) (S : Config) :
    linearPath μ v M n S (knot n k) = prefixValue μ M S k / Real.sqrt (v*n) := by
  have h : meshTime n (knot n k) = k := by
    rw [meshTime,knot,mul_div_cancel₀ _ (by positivity),Nat.floor_natCast]
  rw [linearPath,interpolate_knot hn _ hk,unitPath_eq,h]

theorem interpolated_limit (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i) :
    PathLimit interval atTop (fun i => (law (M i) (N i)).toMeasure)
      (fun i => linearPath μ v (M i) (N i)) Q B := by
  apply (grid_limit h hB N M hn hm hd).transfer_all
  filter_upwards [hB.paths] with ω hω
  intro ε he
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [hn.eventually (interpolate_close hω he)] with i hi
  exact fun S => hi _


end
end FirstBatch.IV.Grid
