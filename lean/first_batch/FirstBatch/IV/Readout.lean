import FirstBatch.IV.Travel
import FirstBatch.IV.Polylog

/-! # Reading the integer-time process at rounded observation times -/

open Filter Topology Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid

variable {b n i : ℕ} {v μ t ε : ℝ}

def ratio (b n : ℕ) := Real.sqrt ((horizon b n:ℝ)/clock b n)

lemma ratio_limit (hb : 0 < b) : Tendsto (ratio b) atTop (𝓝 1) := by
  have hi := (tendsto_const_nhds (x := tolerance b)).div_atTop (travel_tendsto hb)
  have hu := (tendsto_const_nhds (x := (1:ℝ))).add hi
  rw [add_zero] at hu
  have ht : Tendsto (fun n => (horizon b n:ℝ)/clock b n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [(travel_tendsto hb).eventually (eventually_gt_atTop 0)] with n hn
      exact (one_le_div hn).mpr (horizon_interval b n).1
    · filter_upwards [(travel_tendsto hb).eventually (eventually_gt_atTop 0)] with n hn
      have h := div_le_div_of_nonneg_right (horizon_interval b n).2 hn.le
      rw [add_div,div_self hn.ne'] at h
      exact h
  simpa only [Real.sqrt_one] using ht.sqrt

lemma ratio_eq (b n : ℕ) (hv : 0 < v) :
    ratio b n = Real.sqrt (v*horizon b n) / (volatility b v * fourthRoot n) := by
  have h : 0 ≤ v * speed b := mul_nonneg hv.le (speed_nonneg b)
  rw [ratio,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul hv.le,volatility,fourthRoot,
    ← Real.sqrt_mul h, mul_assoc]
  change _ = Real.sqrt v * _ / Real.sqrt (v * clock b n)
  rw [Real.sqrt_mul hv.le,mul_div_mul_left _ _ (Real.sqrt_pos.mpr hv).ne']

lemma sample_floor (b n i : ℕ) : ⌊(horizon b n:ℝ)*sampleTime b n i⌋₊ = i := by
  have h := horizon_pos b n
  rw [sampleTime,mul_div_cancel₀ _ (by positivity),Nat.floor_natCast]

def readout (b n : ℕ) (μ v : ℝ) (S : Config) (i : ℕ) :=
  (F (S ∩ window 0 (i*mesh b n)) - μ * i) / (volatility b v * fourthRoot n)

def input (b n : ℕ) (μ v : ℝ) (S : Config) :=
  unitPath μ v (mesh b n) (horizon b n) S

lemma readout_eq (b n i : ℕ) (μ : ℝ) (hv : 0 < v) (S : Config) :
    readout b n μ v S i = ratio b n * input b n μ v S (sampleTime b n i) := by
  have h := horizon_pos b n
  have hp : Real.sqrt (v*horizon b n) ≠ 0 := by positivity
  rw [readout,input,unitPath,sample_floor,ratio_eq _ _ hv,div_mul_div_comm,
    mul_comm (Real.sqrt _),mul_div_mul_right _ _ hp]

lemma ratio_clock_local (hb : 0 < b) {B : Trajectory}
    (hB : ContinuousOn B (Set.Icc 0 1)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ W : Trajectory, NearOn (Set.Icc 0 1) W B δ →
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, inRange b n t i →
        |ratio b n * W (sampleTime b n i) - sqrtLimit B t| < ε := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  simp only [Real.norm_eq_abs] at hK
  have hK₀ := (abs_nonneg _).trans (hK 0 (by simp))
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨η,hη,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hB) (ε/8) hδ
  have ht : Tendsto (fun n => 2 * tolerance b / horizon b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (horizon_tendsto hb))
  refine ⟨ε/8,hδ,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hη),
    (ratio_limit hb).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    Metric.tendsto_nhds.mp (ratio_limit hb) (ε / (2*(K+1))) (by positivity)]
      with n hn hr hu W hw t ht' i hi
  have hs : Real.sqrt t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt ht'.2⟩
  have ha := sampleTime_mem hi.1
  have hc := hf _ ha _ hs (by rw [Real.dist_eq]; exact (sampleTime_close ht' hi).trans_lt hn)
  rw [Real.dist_eq] at hc hu
  let w := W (sampleTime b n i)
  let z := B (Real.sqrt t)
  have hwz : |w - z| < ε/4 := by
    apply (abs_sub_le _ (B (sampleTime b n i)) _).trans_lt
    linarith [hw _ ha]
  have hz : |z| ≤ K+1 := (hK _ hs).trans (le_add_of_nonneg_right zero_le_one)
  have he : |ratio b n - 1| * |z| < ε/2 := by
    apply (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_lt
    linarith [(lt_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp hu]
  have he' : |ratio b n| * |w-z| < ε/2 := by
    rw [abs_of_nonneg (show 0 ≤ ratio b n from Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)).trans_lt ?_
    linarith
  change |ratio b n * w - z| < ε
  rw [show ratio b n * w - z = ratio b n * (w-z) + (ratio b n-1)*z by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul]
  linarith

end
end FirstBatch.IV.ClockGrid
