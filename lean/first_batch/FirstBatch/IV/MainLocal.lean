import FirstBatch.IV.Readout

/-! # Deterministic squeezing between adjacent integer-time observations -/

open Filter Topology Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid Slot

variable {b n i : ℕ} {v μ t ε : ℝ}

def level (b n : ℕ) (S : Config) (i : ℕ) := F (S ∩ window 0 (i*mesh b n))

lemma level_bracket (b n : ℕ) (S : Config) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j : ℕ, inRange b n t i ∧ inRange b n t j ∧
      level b n S i ≤ observed b n S ⌊n*t⌋₊ ∧
        observed b n S ⌊n*t⌋₊ ≤ level b n S j := by
  obtain ⟨i,j,hi,hj,hl,hr⟩ := bracket b n ht
  refine ⟨i,j,hi,hj,?_,?_⟩
  · exact logPacks_mono _ (inter_subset_inter (Subset.refl _) (window_mono le_rfl hl))
  · exact logPacks_mono _ (inter_subset_inter (Subset.refl _) (window_mono le_rfl hr))

lemma shift_bound (hμ : 0 ≤ μ) (hi : inRange b n t i) :
    |μ * i - drift b μ * Real.sqrt (n*t)| ≤ μ * tolerance b := by
  rw [drift,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hμ]
  exact mul_le_mul_of_nonneg_left hi.2 hμ

/-- An elementary real sandwich, also used at the final time. -/
lemma bracket_error {x y l u L U c D E G : ℝ}
    (hx : |x - y| ≤ E) (hl : l ≤ y) (hu : y ≤ u)
    (hL : |L - c| ≤ G) (hU : |U - c| ≤ G) (hD : 0 ≤ D) :
    (l-L)/D - (E+G)/D ≤ (x-c)/D ∧ (x-c)/D ≤ (u-U)/D + (E+G)/D := by
  rw [← sub_div,← add_div]
  rw [abs_le] at hx hL hU
  exact ⟨div_le_div_of_nonneg_right (by linarith) hD,
    div_le_div_of_nonneg_right (by linarith) hD⟩

def good (b n : ℕ) (z : Joint b) :=
  Matched n (rangeLimit b n) z ∧ totalError n (rangeLimit b n) z ≤ (ell n)^6

def loss (b n : ℕ) (μ v : ℝ) :=
  ((ell n)^6 + μ * tolerance b) / (volatility b v * fourthRoot n)

lemma loss_tendsto (b : ℕ) (μ v : ℝ) :
    Tendsto (fun n => loss b n μ v) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => fourthRoot n) atTop atTop :=
    fourthRoot_tendsto.comp tendsto_natCast_atTop_atTop
  have h₂ := (ell_small 6).add ((tendsto_const_nhds (x := μ*tolerance b)).div_atTop h₁)
  have h := h₂.div_const (volatility b v)
  rw [add_zero,zero_div] at h
  exact h.congr (fun _ => by dsimp only [loss]; rw [← add_div,div_div,mul_comm _ (volatility b v)])

lemma main_sandwich (hb : 0 < b) (hμ : 0 ≤ μ) (hv : 0 < v) {z : Joint b}
    (hz : good b n z) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j : ℕ, inRange b n t i ∧ inRange b n t j ∧
      readout b n μ v z.fine i - loss b n μ v ≤
        mainPath (path z.x) (drift b μ) (volatility b v) n t ∧
      mainPath (path z.x) (drift b μ) (volatility b v) n t ≤
        readout b n μ v z.fine j + loss b n μ v := by
  obtain ⟨i,j,hi,hj,hl,hr⟩ := level_bracket b n z.fine ht
  have hx := (all_prefix hb (rangeLimit_nonneg _ _) hz.1 (div_floor_le _ ht)).trans hz.2
  exact ⟨i,j,hi,hj,bracket_error hx hl hr (shift_bound hμ hi) (shift_bound hμ hj)
    (mul_nonneg (volatility_pos hb hv).le (Real.sqrt_nonneg _))⟩

theorem main_local (hb : 0 < b) (hμ : 0 < μ) (hv : 0 < v)
    {B : Trajectory} (hB : ContinuousOn B (Set.Icc 0 1)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z : Joint b, good b n z →
      NearOn (Set.Icc 0 1) (input b n μ v z.fine) B δ →
      NearOn (Set.Icc 0 1)
        (mainPath (path z.x) (drift b μ) (volatility b v) n) (sqrtLimit B) ε := by
  obtain ⟨δ,hδ,hh⟩ := ratio_clock_local hb hB (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh,(loss_tendsto b μ v).eventually (gt_mem_nhds (half_pos hε))]
    with n hn hu z hz hz' t ht
  obtain ⟨i,j,hi,hj,hl,hr⟩ := main_sandwich hb hμ.le hv hz ht
  rw [readout_eq _ _ _ _ hv] at hl hr
  have h₁ := abs_lt.mp (hn _ hz' t ht i hi)
  have h₂ := abs_lt.mp (hn _ hz' t ht j hj)
  rw [abs_lt]
  constructor <;> linarith

end
end FirstBatch.IV.ClockGrid
