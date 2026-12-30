import FirstBatch.IV.Travel
import FirstBatch.IV.CLTPoissonClock

/-! # Exact all-prefix clocks and deterministic factors, (6.1)–(6.7) -/

open Filter Topology

namespace FirstBatch.IV.Poisson

noncomputable section
open ClockGrid

variable {b n : ℕ} {t μ v : ℝ}

def sn (n : ℕ) (t : ℝ) :=
  Real.sqrt (((⌊(n:ℝ)*t⌋₊:ℝ)+1) / ((n:ℝ)+1))

theorem equation61 (hb : 0 < b) (n : ℕ) (t : ℝ) :
    clock b (⌊(n:ℝ)*t⌋₊+1) / clock b (n+1) = sn n t := by
  rw [clock,clock,mul_div_mul_left _ _ (show 2*Real.sqrt b ≠ 0 by positivity),sn,Real.sqrt_div (by positivity)]
  push_cast
  rfl

lemma sn_mem (n : ℕ) : Set.MapsTo (sn n) Grid.interval Grid.interval := by
  intro t ht
  have h : (⌊(n:ℝ)*t⌋₊:ℝ) ≤ n := by exact_mod_cast div_floor_le n ht
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩⟩
  rw [one_pow,div_le_one (by positivity)]
  exact add_le_add_right h _

lemma sqrt_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x-y| := by
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _),sq_abs]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]

theorem equation62 (n : ℕ) (ht : t ∈ Grid.interval) :
    |sn n t - Real.sqrt t| ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
  unfold sn
  refine (sqrt_difference (by positivity) ht.1).trans ?_
  rw [show 1 / Real.sqrt ((n:ℝ)+1) = Real.sqrt (1 / ((n:ℝ)+1)) by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one]]
  apply Real.sqrt_le_sqrt
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [abs_le]
  have hn' := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht.1)
  have hu := Nat.lt_floor_add_one ((n:ℝ)*t)
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2
  constructor <;> linarith

theorem clock_sharp (n : ℕ) :
    |sn n 0 - Real.sqrt 0| = 1 / Real.sqrt ((n:ℝ)+1) := by
  simp only [sn,mul_zero,Nat.floor_zero,Nat.cast_zero,zero_add,Real.sqrt_zero,sub_zero,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_div (zero_le_one : (0:ℝ) ≤ 1),Real.sqrt_one]
  exact abs_of_nonneg (by positivity)

theorem sn_limit : TendstoUniformlyOn sn Real.sqrt atTop Grid.interval := by
  have h : Tendsto (fun n : ℕ => 1/Real.sqrt ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sqrt_tends_infty.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  apply uniform_iff_near.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  exact (equation62 n ht).trans_lt hn

theorem equation65 (hv : 0 < v) (b n : ℕ) :
    Real.sqrt (v*clock b (n+1)) = volatility b v * fourthRoot ((n:ℝ)+1) := by
  change Real.sqrt (v*(speed b * Real.sqrt ((n+1:ℕ):ℝ))) = _
  rw [Nat.cast_succ,← mul_assoc,Real.sqrt_mul (mul_nonneg hv.le (speed_nonneg _))]
  rfl

theorem equation66 (μ : ℝ) (b m : ℕ) :
    μ*clock b (m+1) = drift b μ * Real.sqrt ((m:ℝ)+1) := by
  rw [clock,drift,mul_assoc μ,Nat.cast_succ]
  rfl

theorem equation67 (hμ : 0 ≤ μ) (b n : ℕ) (ht : t ∈ Grid.interval) :
    0 ≤ μ*clock b (⌊(n:ℝ)*t⌋₊+1) - drift b μ * Real.sqrt (n*t) ∧
      μ*clock b (⌊(n:ℝ)*t⌋₊+1) - drift b μ * Real.sqrt (n*t) ≤ drift b μ := by
  have ho := observation_clock b n ht
  rw [drift,mul_assoc]
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left ho.1 hμ),
    sub_le_iff_le_add'.mpr (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ho.2 hμ)⟩

def forwardScale (n : ℕ) := fourthRoot ((n:ℝ)+1) / fourthRoot n

theorem forwardScale_limit : Tendsto forwardScale atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hu := ht.sqrt.sqrt
  rw [Real.sqrt_one,Real.sqrt_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by positivity
  rw [show 1 + 1/(n:ℝ) = ((n:ℝ)+1)/n by rw [add_div,div_self hp.ne'],
    Real.sqrt_div (by positivity),Real.sqrt_div (Real.sqrt_nonneg _)]
  rfl

end
end FirstBatch.IV.Poisson
