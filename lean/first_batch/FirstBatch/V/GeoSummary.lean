import FirstBatch.V.GeoOrders
import FirstBatch.V.GeoCriterion
import FirstBatch.V.RetryMinimax
import FirstBatch.V.Criterion

/-! # Retry estimation, moment criteria and Table 8.1

For integer budgets, transfer the analytic estimates of §8.5 to the
same minimax quantity as Theorem 8.1. Only the same-unit experiment is
considered in this paper. -/

namespace FirstBatch.V
open MeasureTheory Real Asymptotics Filter
open scoped unitInterval ENNReal
noncomputable section

variable (ν : Measure I) [IsProbabilityMeasure ν]

/-- The half-moment condition for the induced waiting-time distribution,
with the convention that the natural number zero means infinity. -/
theorem geo_root_moment :
    retryMoment (1/2) ν < ∞ ↔ finiteTimes (geoMix ν) ∧ Integrable rootTime (geoMix ν) := by
  constructor
  · intro hm
    constructor
    · have hz := ((retryMoment_finite_iff ν (show (0:ℝ)<1/2 by norm_num)).mp hm).1
      rw [finiteTimes,ae_iff]
      simpa only [not_not,Set.setOf_eq_eq_singleton,geoMix_never] using hz
    · apply finite_of_half_bound (C := (retryMoment (1/2) ν).toReal)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : 0 < (n:ℝ) := by positivity
      rw [half_rate _ _ hn,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp
        ((geo_comparison ν hp).2.trans (retryRate_upper ν hp hm))
  · rintro ⟨hf,hi⟩
    apply (retry_root_criterion ν).mp
    apply IsBigO.of_bound (2*√2*(∫ t, rootTime t ∂geoMix ν))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by positivity
    have ha := (geo_comparison ν hp).1
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at ha
    have hb := half_upper hf hi n
    rw [half_rate _ _ hn] at hb
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (retryRate_range ν n).1,
      abs_of_pos (by positivity : 0 < 1/√(n:ℝ)),← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right ha (sqrt_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm (rate _ _)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

namespace Retry

/-- The actual adaptive minimax root mean squared error, in integer budget. -/
def adaptiveRisk (ν : Measure I) (B : ℕ) := rootRisk ν (adaptive B)

theorem constrained_order {A : ℕ → Set (History → ℝ)}
    (hA : ∀ B : ℕ, 0 < B → Between ν B (A B)) :
    (fun B => rootRisk ν (A B)) =Θ[atTop] (fun B => retryRate B ν) := by
  have h (B : ℕ) (hB : 0 < B) := theorem81 (hA B hB) (by positivity)
    (δ := 1/10) (by norm_num) le_rfl
  constructor
  · apply IsBigO.of_bound 6
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
    have hp : 0 ≤ rootRisk ν (A B) := le_trans
      (div_nonneg (retryRate_range ν B).1 (by norm_num : (0:ℝ) ≤ 128)) (h B hB).1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
      abs_of_nonneg (retryRate_range ν B).1]
    exact (h B hB).2.1
  · apply IsBigO.of_bound 128
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
    have hp : 0 ≤ rootRisk ν (A B) := le_trans
      (div_nonneg (retryRate_range ν B).1 (by norm_num : (0:ℝ) ≤ 128)) (h B hB).1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
      abs_of_nonneg (retryRate_range ν B).1]
    linarith only [(h B hB).1]

theorem adaptive_order :
    adaptiveRisk ν =Θ[atTop] (fun B : ℕ => retryRate B ν) :=
  constrained_order ν (A := fun B => adaptive B) (fun B _ => adaptive_class ν (Nat.cast_nonneg B))

theorem adaptive_root_criterion :
    adaptiveRisk ν =O[atTop] (fun B : ℕ => 1/√(B:ℝ)) ↔ retryMoment (1/2) ν < ∞ := by
  rw [← retry_root_criterion]
  exact ⟨fun h => (adaptive_order ν).isBigO_symm.trans h,
    fun h => (adaptive_order ν).isBigO.trans h⟩

theorem adaptive_root_theta_iff :
    adaptiveRisk ν =Θ[atTop] (fun B : ℕ => 1/√(B:ℝ)) ↔ retryMoment (1/2) ν < ∞ := by
  rw [← retry_root_theta_iff]
  exact ⟨fun h => (adaptive_order ν).symm.trans h,fun h => (adaptive_order ν).trans h⟩

theorem adaptive_root_iff_integrable :
    adaptiveRisk ν =Θ[atTop] (fun B : ℕ => 1/√(B:ℝ)) ↔
      ν {0} = 0 ∧ Integrable (fun q : I => 1/√(q:ℝ)) ν := by
  rw [adaptive_root_theta_iff,retryMoment_finite_iff ν (by norm_num)]
  have he (q : I) : (q:ℝ)^(-(1/2:ℝ)) = 1/√(q:ℝ) := by
    rw [rpow_neg q.2.1,← sqrt_eq_rpow,one_div]
  simp_rw [he]

end Retry

namespace PowerLaw
open Retry

variable {ν} {β b₀ : ℝ} (h : PowerLaw ν β b₀)
private theorem transfer {g : ℝ → ℝ} (ho : (fun b => retryRate b ν) =Θ[atTop] g) :
    adaptiveRisk ν =Θ[atTop] (fun n : ℕ => g n) := by
  refine (adaptive_order ν).trans ⟨?_,?_⟩
  · exact ho.isBigO.comp_tendsto tendsto_natCast_atTop_atTop
  · exact ho.isBigO_symm.comp_tendsto tendsto_natCast_atTop_atTop

include h

theorem table_low (hl : β < 1/2) :
    adaptiveRisk ν =Θ[atTop] (fun n : ℕ => (n:ℝ)^(-β)) :=
  transfer (h.order_low hl)

theorem table_critical (he : β = 1/2) :
    adaptiveRisk ν =Θ[atTop] (fun n : ℕ => log (n:ℝ)/√(n:ℝ)) :=
  transfer (h.order_critical he)

theorem table_high (hh : 1/2 < β) :
    adaptiveRisk ν =Θ[atTop] (fun n : ℕ => 1/√(n:ℝ)) :=
  transfer (h.order_high hh)

theorem usual_rate_iff :
    adaptiveRisk ν =Θ[atTop] (fun n : ℕ => 1/√(n:ℝ)) ↔ 1/2 < β := by
  rw [adaptive_root_theta_iff,h.root_moment_finite_iff]

theorem contrast (hl : 1/2 < β) (hh : β ≤ 1) :
    (∫⁻ t, retryTime t ∂geoMix ν) = ∞ ∧
    (adaptiveRisk ν =Θ[atTop] (fun n : ℕ => 1/√(n:ℝ))) :=
  ⟨h.mean_infinite hh,h.table_high hl⟩

end PowerLaw
end
end FirstBatch.V
