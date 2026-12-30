import FirstBatch.IV.HistoryBound
import FirstBatch.IV.Main
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace FirstBatch.IV.Checks
open Finset

/-! Mean versus typical exponent, §6.6. -/

open Real MeasureTheory Filter ClockGrid
open scoped Topology
noncomputable section

variable {b : ℕ} {μ v : ℝ}

lemma mean_rate (hb : 0 < b) :
    Tendsto (fun n : ℕ => log (meanX b n) / √n) atTop (𝓝 (2 * √b)) := by
  have h : Bound logScale 1 (fun n => 2 * √((b:ℝ)*n) - log (meanX b n)) := by
    refine ⟨2 * ((b:ℝ)+2),by positivity,fun n => ⟨sub_nonneg.mpr (upper b n),?_⟩⟩
    change _ ≤ 2 * ((b:ℝ)+2) * (1 + log ((n:ℝ)+2))^1
    rw [pow_one]
    have p : 0 ≤ log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    apply (sub_le_comm.mp (lower b n hb)).trans
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) p]
  have t := h.small.mul (ell_small 0)
  have s := (tendsto_const_nhds (x:=(2:ℝ)*√b)).sub t
  rw [zero_mul,sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < √(n:ℝ) := by positivity
  rw [pow_zero,div_mul_div_comm,mul_one,←sq,fourthRoot_sq (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  ring

lemma inverse_sqrt :
    Tendsto (fun n : ℕ => 1 / √(n:ℝ)) atTop (𝓝 0) := by
  have t := (ell_small 0).mul (ell_small 0)
  rw [zero_mul] at t
  refine t.congr (fun n => ?_)
  rw [pow_zero,div_mul_div_comm,mul_one,←sq,fourthRoot_sq (Nat.cast_nonneg _)]

lemma internal_rate {U : History b} (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => L U n / √n) atTop (𝓝 μ)) :
    Tendsto (fun n : ℕ => log (internal U n) / √n) atTop (𝓝 μ) := by
  have t : Tendsto (fun n : ℕ => (L U n - log b - log (internal U n)) / √n)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inverse_sqrt ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_nonneg (internal_log_error _ hb hn).1 (sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply div_le_div_of_nonneg_right ((internal_log_error _ hb hn).2.trans _) (sqrt_nonneg _)
      exact div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ n from hn))
  have s := (h.sub (inverse_sqrt.const_mul (log b))).sub t
  rw [mul_zero,sub_zero,sub_zero] at s
  exact s.congr (fun n => by ring)

lemma speed_positive (hb : 0 < b) : 0 < 2 * √(b:ℝ) := by positivity

/-- The two different rates in (6.27) and (6.28), including the almost
sure ratio of the log counts and its counterpart in probability. -/
theorem exponent_gap (hb : 0 < b) (h : Grid.Absolute μ v) :
    drift b μ < 2 * √b ∧
    Tendsto (fun n : ℕ => log (meanX b n) / √n) atTop (𝓝 (2 * √b)) ∧
    (∀ᵐ ω ∂pointerLaw b, Tendsto (fun n : ℕ => L (history ω) n / √n)
        atTop (𝓝 (drift b μ)) ∧
      Tendsto (fun n : ℕ => log (internal (history ω) n) / √n) atTop (𝓝 (drift b μ)) ∧
      Tendsto (fun n : ℕ => L (history ω) n / log (meanX b n)) atTop (𝓝 μ)) ∧
    TendstoInMeasure (pointerLaw b) (fun n ω => L (history ω) n / log (meanX b n))
        atTop (fun _ => μ) := by
  have a := (h.forward hb Wiener.standard).strong
  have r : ∀ᵐ ω ∂pointerLaw b,
      Tendsto (fun n : ℕ => L (history ω) n / log (meanX b n)) atTop (𝓝 μ) := by
    filter_upwards [a] with ω hw
    have t := hw.div (mean_rate hb) (speed_positive hb).ne'
    rw [show drift b μ / (2*√b) = μ by rw [drift_eq]; field_simp; ring] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : √(n:ℝ) ≠ 0) _ _
  refine ⟨?_,mean_rate hb,?_,tendstoInMeasure_of_tendsto_ae ?_ r⟩
  · rw [drift_eq]
    exact mul_lt_mul_of_pos_right (by linarith [h.strict.2.1]) (by positivity)
  · filter_upwards [a,r] with ω hw hr
    exact ⟨hw,internal_rate hb hw,hr⟩
  · exact fun n => ((measurable_L b n).div_const _).aestronglyMeasurable

/-- The normalization in (6.28), explicitly also in probability. -/
theorem eq628 (hb : 0 < b) (h : Grid.Absolute μ v) :
    (∀ᵐ ω ∂pointerLaw b,
      Tendsto (fun n : ℕ => L (history ω) n / (2 * μ * √((b:ℝ)*n))) atTop (𝓝 1)) ∧
    TendstoInMeasure (pointerLaw b)
      (fun n ω => L (history ω) n / (2 * μ * √((b:ℝ)*n))) atTop (fun _ => 1) := by
  have a : ∀ᵐ ω ∂pointerLaw b,
      Tendsto (fun n : ℕ => L (history ω) n / (2 * μ * √((b:ℝ)*n))) atTop (𝓝 1) := by
    filter_upwards [(h.forward hb Wiener.standard).strong] with ω hw
    have t := hw.div_const (drift b μ)
    rw [div_self (drift_pos hb h.strict.1).ne'] at t
    exact t.congr (fun n => by
      rw [drift_eq,Real.sqrt_mul (Nat.cast_nonneg _)]
      ring)
  exact ⟨a,tendstoInMeasure_of_tendsto_ae
    (fun n => ((measurable_L b n).div_const _).aestronglyMeasurable) a⟩

#print axioms exponent_gap
#print axioms eq628
end
end FirstBatch.IV.Checks
