import FirstBatch.IV.PPPCutCount

/-! # Summability of the right side of (3.13), with an explicit constant -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real
open scoped Classical ENNReal
noncomputable section

def step (p : ℝ) := Real.exp (-decay p / p)
def uniformBound (p : ℝ) := scale p * (1 / (1 - step p))^2

lemma step_pos (p : ℝ) : 0 < step p := Real.exp_pos _

lemma step_lt {p : ℝ} (hp : 0 < p) : step p < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (decay_pos hp)) hp)

lemma uniformBound_pos {p : ℝ} (hp : 0 < p) : 0 < uniformBound p :=
  mul_pos (scale_pos hp) (pow_pos (one_div_pos.mpr (sub_pos.mpr (step_lt hp))) _)

lemma step_sum {p : ℝ} (hp : 0 < p) (m : ℕ) :
    (∑ i ∈ range m, step p ^ i) ≤ 1 / (1 - step p) := by
  simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (step_pos p).le (step_lt hp)

lemma step2 (p : ℝ) (i j : ℕ) :
    Real.exp (-decay p * ((i:ℝ)+j) / p) = step p ^ i * step p ^ j := by
  rw [step,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

lemma box_sum {p : ℝ} (hp : 0 < p) (s u t : ℝ) :
    (∑ k ∈ bins s u t, scale p * Real.exp (-decay p * ((k.1:ℝ)+k.2) / p)) ≤
      uniformBound p := by
  rw [uniformBound,←Finset.mul_sum,bins,Finset.sum_product]
  simp only [step2,←Finset.mul_sum,←Finset.sum_mul]
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (step_sum hp _) (step_sum hp _)
    (sum_nonneg fun _ _ => pow_nonneg (step_pos p).le _)
      (one_div_pos.mpr (sub_pos.mpr (step_lt hp))).le) (scale_pos hp).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t p : ℝ} {N : ℕ}

def normSeries (P : Measure Ω) (A : ℕ → Ω → Cloud) (N : ℕ) (s u t p : ℝ) :=
  ∑' k : Index, eLpNorm (fun ω => term s u t (A N ω) k) (ENNReal.ofReal p) P

lemma series_finite (P : Measure Ω) (A : ℕ → Ω → Cloud) (N : ℕ) (s u t p : ℝ) :
    normSeries P A N s u t p =
      ∑ k ∈ bins s u t, eLpNorm (fun ω => term s u t (A N ω) k) (ENNReal.ofReal p) P := by
  apply tsum_eq_sum
  intro k hk
  rw [show (fun ω => term s u t (A N ω) k) = 0 from funext fun _ => off_bins hk _]
  exact eLpNorm_zero

variable [IsProbabilityMeasure P] (h : Process P A ρ) (hr : Intensity ρ)
  (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N)
include h hr h₀ hs ht hn

theorem series_bound (hp : 0 < p) :
    normSeries P A N s u t p ≤ ENNReal.ofReal (uniformBound p) := by
  rw [series_finite]
  have e := fun k hk => (eq312 h hr h₀ hn hs ht (k := k) hk hp).2
  refine (sum_le_sum e).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (scale_pos hp).le
    (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (box_sum hp s u t)

end
end FirstBatch.IV.Poisson.Cut
