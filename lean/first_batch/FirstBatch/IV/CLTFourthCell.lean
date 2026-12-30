import FirstBatch.IV.CLTFourthGrid

/-! # IV (4.25)–(4.26), Appendix C.4. Single interpolation cells -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} {A : ℕ → Ω → Cloud} {μ v C s t T : ℝ} {i j : ℕ}

def InCell (T : ℝ) (i : ℕ) (t : ℝ) := (i:ℝ) ≤ T*t ∧ T*t ≤ i+1

lemma InCell.bounds (h : InCell T i t) (hT : 0 < T) :
    (i:ℝ)/T ≤ t ∧ t ≤ ↑(i+1:ℕ)/T := by
  rw [div_le_iff₀ hT,le_div_iff₀ hT,mul_comm t,Nat.cast_succ]
  exact h

lemma InCell.left (hT : 0 < T) (i : ℕ) : InCell T i ((i:ℝ)/T) := by
  unfold InCell
  rw [mul_div_cancel₀ _ hT.ne']
  exact ⟨le_rfl,by linarith⟩

lemma InCell.right (hT : 0 < T) (i : ℕ) : InCell T i (↑(i+1:ℕ)/T) := by
  unfold InCell
  rw [mul_div_cancel₀ _ hT.ne',Nat.cast_succ]
  exact ⟨by linarith,le_rfl⟩

lemma find_cell (hT : 0 < T) (ht : t ∈ Grid.interval) :
    ∃ i < ⌈T⌉₊, InCell T i t := by
  have hn := hT.trans_le (Nat.le_ceil T)
  obtain ⟨i,hi⟩ := covered (Nat.ceil_pos.mpr hT) (horizonClock_maps hT ht)
  have u := cell_bounds hi
  rw [horizonClock,mul_div_cancel₀ _ hn.ne'] at u
  exact ⟨i,i.isLt,u⟩

lemma InCell.gap (hs : InCell T i s) (ht : InCell T i t) (hT : 0 < T) :
    T*|t-s| ≤ 1 := by
  rw [← abs_of_pos hT,← abs_mul,mul_sub,abs_le]
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

/-- Formula (C.11), for any two times in the same closed cell, including
the last cell before truncation at a nonintegral horizon. -/
lemma lineY_delta (A : ℕ → Ω → Cloud) (μ : ℝ) (hv : 0 < v) (hT : 0 < T)
    (ω : Ω) (hi : i < ⌈T⌉₊) (hs : InCell T i s) (ht : InCell T i t) :
    lineY A μ v T ω t - lineY A μ v T ω s =
      T*(t-s)*(Y A μ v T ω (↑(i+1:ℕ)/T) - Y A μ v T ω ((i:ℝ)/T)) := by
  rw [lineY_cell A μ hv hT ω hi ht.1 ht.2,lineY_cell A μ hv hT ω hi hs.1 hs.2]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Formula (C.12). -/
lemma OnIntegers.same_cell (h : OnIntegers P A μ C) (hv : 0 < v) (hT : 0 < T)
    (hi : i < ⌈T⌉₊) (hs : InCell T i s) (ht : InCell T i t) :
    Fourth P (fun ω => lineY A μ v T ω t - lineY A μ v T ω s)
      ((T*|t-s|)^4 * (C/v^2/T^2)) := by
  have he := ((h.unit hv hT i).scale (T*(t-s))).congr
    (fun ω => (lineY_delta A μ hv hT ω hi hs ht).symm)
  simpa only [abs_mul,abs_of_pos hT] using he

/-- Formula (C.13). -/
lemma OnIntegers.local_bound (h : OnIntegers P A μ C) (hC : 0 ≤ C) (hv : 0 < v) (hT : 0 < T)
    (hi : i < ⌈T⌉₊) (hs : InCell T i s) (ht : InCell T i t) :
    Fourth P (fun ω => lineY A μ v T ω t - lineY A μ v T ω s)
      (C/v^2 * (t-s)^2) := by
  refine (h.same_cell hv hT hi hs ht).of_le ?_
  have hg := hs.gap ht hT
  calc
    _ = (C/v^2 * (t-s)^2) * (T*|t-s|)^2 := by
      rw [show 4 = 2*2 from rfl,pow_mul,mul_pow,sq_abs]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((pow_le_pow_left₀ (by positivity) hg 2).trans_eq (one_pow _))

lemma OnIntegers.knot_bound (h : OnIntegers P A μ C) (hv : 0 < v) (hT : 0 < T)
    (hi : i ≤ j) (hj : j ≤ ⌈T⌉₊) :
    Fourth P (fun ω => lineY A μ v T ω ((j:ℝ)/T) - lineY A μ v T ω ((i:ℝ)/T))
      (C/v^2 * ((j:ℝ)/T - i/T)^2) := by
  refine (h.normalized hv hT hi).congr ?_
  intro ω
  rw [lineY_knot A μ hv hT ω hj,lineY_knot A μ hv hT ω (hi.trans hj)]


end
end FirstBatch.IV.Poisson
