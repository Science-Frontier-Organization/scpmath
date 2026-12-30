import FirstBatch.IV.CLTFourthCell

/-! # Cellwise interpolation comparison (4.27), (4.28) and (C.14) -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω}
    {μ v T t : ℝ} {i : ℕ}

def unitDelta (A : ℕ → Ω → Cloud) (μ v T : ℝ) (i : ℕ) (ω : Ω) :=
  Y A μ v T ω (↑(i+1:ℕ)/T) - Y A μ v T ω ((i:ℝ)/T)

lemma unitDelta_eq (A : ℕ → Ω → Cloud) (μ v : ℝ) (hT : 0 < T) (i : ℕ) (ω : Ω) :
    unitDelta A μ v T i ω =
      (F A ω (↑(i+1:ℕ)) - F A ω i) / Real.sqrt (v*T) - μ/Real.sqrt (v*T) := by
  simp only [unitDelta,Y,mul_div_cancel₀ _ hT.ne',Nat.cast_succ]
  ring

lemma interpolation_gap (a b x u : ℝ) (hx : a ≤ x) (hy : x ≤ b) (hu : 0 ≤ u) (hv : u ≤ 1) :
    |x - ((1-u)*a + u*b)| ≤ b-a := by
  have h₁ := mul_nonneg hu (sub_nonneg.mpr (hx.trans hy))
  have h₂ := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hx.trans hy))
  rw [abs_le]
  constructor <;> linarith

/-- The drift in Y is exactly the drift in its linear interpolant. -/
theorem lineY_comparison (h : coherent A ω) (μ : ℝ) (hv : 0 < v) (hT : 0 < T)
    (hi : i < ⌈T⌉₊) (ht : InCell T i t) :
    |Y A μ v T ω t - lineY A μ v T ω t| ≤
      (F A ω (↑(i+1:ℕ)) - F A ω i) / Real.sqrt (v*T) ∧
    (F A ω (↑(i+1:ℕ)) - F A ω i) / Real.sqrt (v*T) ≤
      |unitDelta A μ v T i ω| + μ/Real.sqrt (v*T) := by
  constructor
  · let u := T*t-i
    have hu : 0 ≤ u := sub_nonneg.mpr ht.1
    have hu' : u ≤ 1 := by unfold u; linarith [ht.2]
    have h₁ := F_mono h ht.1
    have h₂ := F_mono h (show T*t ≤ ↑(i+1:ℕ) by simpa using ht.2)
    have h₃ := interpolation_gap _ _ _ _ h₁ h₂ hu hu'
    have he : Y A μ v T ω t - lineY A μ v T ω t =
        (F A ω (T*t) - ((1-u)*F A ω i + u*F A ω (↑(i+1:ℕ)))) / Real.sqrt (v*T) := by
      rw [lineY_cell A μ hv hT ω hi ht.1 ht.2]
      simp only [Y,mul_div_cancel₀ _ hT.ne',u,Nat.cast_succ]
      ring
    rw [he,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right h₃ (Real.sqrt_nonneg _)
  · rw [unitDelta_eq A μ v hT i ω,← sub_le_iff_le_add]
    exact le_abs_self _

def largeStep (A : ℕ → Ω → Cloud) (μ v T ε : ℝ) :=
  ⋃ i : Fin ⌈T⌉₊, {ω | ε ≤ |unitDelta A μ v T i ω|}

def largeGap (A : ℕ → Ω → Cloud) (μ v T ε : ℝ) :=
  {ω | ∃ t ∈ Grid.interval, ε < |Y A μ v T ω t - lineY A μ v T ω t|}

theorem largeGap_imp {ε : ℝ} (h : coherent A ω) (hv : 0 < v) (hT : 0 < T)
    (hm : μ/Real.sqrt (v*T) ≤ ε/2) (hg : ω ∈ largeGap A μ v T ε) :
    ω ∈ largeStep A μ v T (ε/2) := by
  obtain ⟨t,ht,hg⟩ := hg
  obtain ⟨i,hi,hc⟩ := find_cell hT ht
  obtain ⟨a,c⟩ := lineY_comparison h μ hv hT hi hc
  exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,show ε/2 ≤ |unitDelta A μ v T i ω| by linarith⟩


end
end FirstBatch.IV.Poisson
