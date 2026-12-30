import FirstBatch.V.AfterRisk
import FirstBatch.V.GeoSummary

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


open Asymptotics

variable (ν : Measure I) [IsProbabilityMeasure ν]

def fullRisk (B : ℕ) := rootRisk ν B

theorem full_order : fullRisk ν =Θ[atTop] (fun B : ℕ => retryRate B ν) := by
  have h (B : ℕ) (hb : 0 < B) := theorem81 ν (B:=(B:ℝ)) (by positivity)
    (δ:=1/10) (by norm_num) le_rfl
  have a (B : ℕ) (hb : 0 < B) : 0 ≤ fullRisk ν B :=
    le_trans (div_nonneg (retryRate_range ν B).1 (by norm_num : (0:ℝ) ≤ 128)) (h B hb).1
  constructor
  · apply IsBigO.of_bound 6
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hb
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (a B hb),
      abs_of_nonneg (retryRate_range ν B).1]
    exact (h B hb).2.1
  · apply IsBigO.of_bound 128
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hb
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (a B hb),
      abs_of_nonneg (retryRate_range ν B).1]
    unfold fullRisk
    linarith only [(h B hb).1]

theorem same_order : fullRisk ν =Θ[atTop] adaptiveRisk ν :=
  (full_order ν).trans (adaptive_order ν).symm

theorem negative_moment :
    fullRisk ν =Θ[atTop] (fun B : ℕ => 1/√(B:ℝ)) ↔
      ν {0} = 0 ∧ Integrable (fun q : I => 1/√(q:ℝ)) ν := by
  rw [← adaptive_root_iff_integrable]
  exact ⟨fun h => (same_order ν).symm.trans h,fun h => (same_order ν).trans h⟩

theorem table81 {β b₀ : ℝ} (h : PowerLaw ν β b₀) :
    (β < 1/2 → fullRisk ν =Θ[atTop] (fun n : ℕ => (n:ℝ)^(-β))) ∧
    (β = 1/2 → fullRisk ν =Θ[atTop] (fun n : ℕ => log (n:ℝ)/√(n:ℝ))) ∧
    (1/2 < β → fullRisk ν =Θ[atTop] (fun n : ℕ => 1/√(n:ℝ))) :=
  ⟨fun e => (same_order ν).trans (h.table_low e),
    fun e => (same_order ν).trans (h.table_critical e),
    fun e => (same_order ν).trans (h.table_high e)⟩

#print axioms table81
#print axioms negative_moment

end Retry.After

end
end FirstBatch.V
