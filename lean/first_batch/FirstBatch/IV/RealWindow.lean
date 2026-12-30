import FirstBatch.IV.RasterDominated
import Mathlib.Probability.Variance

/-! # Approximating an arbitrary real horizon by a final partial grid window -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → Cloud} {N M n : ℕ} {t : ℝ}

def m (P : Measure Ω) (A : ℕ → Ω → Cloud) (t : ℝ) := ∫ ω, F A ω t ∂P

def V (P : Measure Ω) (A : ℕ → Ω → Cloud) (t : ℝ) :=
  ProbabilityTheory.variance (fun ω => F A ω t) P

variable [IsProbabilityMeasure P]

theorem Process.part_mean_limit (h : Process P A volume) (ht : t ≤ N) :
    Tendsto (fun M => (Grid.law M N).avg (part M t)) atTop (𝓝 (m P A t)) := by
  simpa only [pow_one] using h.part_power_limit ht 1

theorem Process.part_var_limit (h : Process P A volume) (ht : t ≤ N) :
    Tendsto (fun M => (Grid.law M N).var (part M t)) atTop (𝓝 (V P A t)) := by
  have hi := (memLp_two_iff_integrable_sq (h.F_coord t).aestronglyMeasurable).mpr
    (h.integrable_F_pow t 2).1
  simp only [V,ProbabilityTheory.variance_def' hi,FiniteLaw.var_def]
  exact (h.part_power_limit ht 2).sub ((h.part_mean_limit ht).pow 2)

lemma pre_le_part (M : ℕ) (S : Grid.Config) (hn : (n:ℝ) ≤ t) :
    Grid.pre M n S ≤ part M t S := by
  have hh := cell_mono M hn
  rw [cell_nat] at hh
  exact logPacks_mono _ (Finset.inter_subset_inter (Finset.Subset.refl S) (Grid.window_mono le_rfl hh))

lemma unit_grid_moment (hM : 0 < M) (n k : ℕ) :
    (Grid.law M (n+1)).avg (fun S => |Grid.F S - Grid.pre M n S|^k) ≤
      2^k * ((1+(k:ℝ))^k + (k:ℝ)^k * 129) := by
  have h₁ := Grid.defect_moment (Grid.base_regular hM) 0 (n*M) ((n+1)*M) k
  have h₂ := Grid.raw_moment hM 1 k
  have he (S : Grid.Config) (hS : S ∈ (Grid.law M (n+1)).atoms) :
      |Grid.F S - Grid.pre M n S|^k ≤ (2:ℝ)^k *
        ((Grid.post M n 1 S)^k + (Grid.defect M n S)^k) := by
    rw [Grid.split_eq hS,add_assoc,add_sub_cancel_left]
    have hh := abs_add_pow_le (Grid.post M n 1 S) (Grid.defect M n S) k
    rwa [abs_of_nonneg (show 0 ≤ Grid.post M n 1 S from Grid.F_nonneg _),
      abs_of_nonneg (show 0 ≤ Grid.defect M n S from cutDefect_nonneg _ _ _)] at hh
  refine ((Grid.law M (n+1)).avg_mono he).trans ?_
  rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,Grid.post_law M n 1 (fun x => x^k)]
  rw [Nat.cast_one,one_pow] at h₂
  exact mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity)

lemma part_compare (hM : 0 < M) (hn : (n:ℝ) ≤ t) :
    (Grid.law M (n+1)).avg (fun S => (part M t S - Grid.F S)^2) ≤ 46^2 := by
  refine le_trans ?_ ((unit_grid_moment hM n 2).trans (by norm_num : _ ≤ (46:ℝ)^2))
  apply FiniteLaw.avg_mono
  intro S _
  rw [← sq_abs,abs_sub_comm (part M t S),abs_of_nonneg (sub_nonneg.mpr (part_le _ _ _))]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (part_le _ _ _))
  exact (sub_le_sub_left (pre_le_part M S hn) _).trans (le_abs_self _)

lemma part_mean_estimate {μ v : ℝ} (g : Grid.Absolute μ v) (hM : 0 < M)
    (hf : (n+1)^3 ≤ M) (hn : (n:ℝ) ≤ t) (hn' : t ≤ (n:ℝ)+1) :
    |(Grid.law M (n+1)).avg (part M t) - μ*t| ≤ 584 := by
  have he := FiniteLaw.mean_compare _ (by norm_num) (part_compare hM hn)
  have hh := g.meanApprox (n+1) M hM hf
  rw [Nat.cast_add,Nat.cast_one] at hh
  unfold Grid.mean at hh
  rw [abs_le] at he hh ⊢
  constructor <;> nlinarith [g.strict.1,g.strict.2.1]

lemma part_var_estimate {μ v : ℝ} (g : Grid.Absolute μ v) (hM : 0 < M)
    (hf : (n+1)^3 ≤ M) (hn : (n:ℝ) ≤ t) (hn' : t ≤ (n:ℝ)+1) (ht : 1 ≤ t) :
    |(Grid.law M (n+1)).var (part M t) - v*t| ≤ 2200000 * Real.sqrt t := by
  have he := FiniteLaw.var_compare _ (by norm_num) (part_compare hM hn)
  have hh := g.varApprox (n+1) M hM hf
  have hs : Real.sqrt (Grid.variance M (n+1)) ≤ 1000 * Real.sqrt ((n+1:ℕ):ℝ) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [Grid.variance_linear hM (n+1)]⟩
  have hsn : Real.sqrt ((n+1:ℕ):ℝ) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ t),Nat.cast_succ]
    exact ⟨by positivity,by linarith⟩
  have hz : |v*((n+1:ℕ):ℝ) - v*t| ≤ 1000000 := by
    rw [Nat.cast_succ,abs_le]
    constructor <;> nlinarith [g.strict.2.2,g.varHigh]
  unfold Grid.variance at hs hh
  rw [abs_le] at he hh hz ⊢
  constructor <;> linarith [Real.one_le_sqrt.mpr ht]

end
end FirstBatch.IV.Poisson
