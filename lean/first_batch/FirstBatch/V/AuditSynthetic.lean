import FirstBatch.V.AuditRenewal
import FirstBatch.V.RoundMoments
import FirstBatch.V.RMS
import FirstBatch.V.Purchase
import Mathlib.Tactic.FinCases
import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

open Real
open scoped unitInterval

/-- The five input laws of src/retry.py, using ten equiprobable tickets.
Time 0 codes the missing time in an unfinished case. -/
def synthetic (i : Fin 5) (j : Fin 10) : Case :=
  match i.val with
  | 0 => if j.val < 6 then (1,0) else if j.val < 8 then (4,1) else
      if j.val < 9 then (11,1) else (0,1)
  | 1 => if j.val < 2 then (1,1) else if j.val < 7 then (3,0) else (14,1)
  | 2 => (0,1)
  | 3 => (1,0)
  | _ => if j.val < 5 then (2,1) else (4,0)

def ticket : PMF (Fin 10) := PMF.ofFintype (fun _ => ENNReal.ofReal (1/10)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
  norm_num)

def baseLaw (i : Fin 5) := ticket.toMeasure.map (synthetic i)
instance base_prob (i : Fin 5) : IsProbabilityMeasure (baseLaw i) :=
  ⟨by rw [baseLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

def momentCheck (i : Fin 5) (H : ℕ) :=
  let P := baseLaw i
  let R := experiment P
  let a := half H (marginal P)
  (∫ x, cost H x ∂R) = (∫ x, series (billed x.1 H) ∂P) ∧
  (∫ x, obs H x ∂R) = lowerMean (some H) P ∧
  (∫ x, proxy H x ∂R) = mass (some H) (marginal P) ∧
  (∫ x, obs H x ^ 2 ∂R) ≤ a ∧ (∫ x, proxy H x ^ 2 ∂R) ≤ a ∧
  a ≤ (∫ x, cost H x ∂R) ∧ (∫ x, cost H x ∂R) ≤ 2*a ∧
  ∀ x, 1 ≤ cost H x ∧ cost H x ≤ H

theorem moments325 :
    Fintype.card (Fin 5 × Fin 65) = 325 ∧
    ∀ (i : Fin 5) (h : Fin 65), momentCheck i (h.val+1) := by
  refine ⟨by simp,fun i h => ⟨?_,lemma41 _ h.val.succ_pos⟩⟩
  rw [integral_prod _ (cost_int _ h.val.succ_pos)]
  simp only [cond_cost]

/-- The finite checks use the earlier horizon min(D,m), not the
smaller horizon of the confidence construction. -/
def oldCap : Fin 4 → Cap := ![none,some 3,some 5,some 11]
def renewalCheck (P : Measure Case) [IsProbabilityMeasure P] (H m : ℕ) :=
  let μ := dataLaw P
  (∫ w, raw H m w ∂μ) = lowerMean (some H) P ∧
  (∫ w, rawJ H m w ∂μ) = mass (some H) (marginal P) ∧
  ∀ n, μ.real {w | done (cost H) m w = n} =
    μ.real {w | spent (cost H) n w ≤ m} - μ.real {w | spent (cost H) (n+1) w ≤ m}

theorem renewal (P : Measure Case) [IsProbabilityMeasure P] {H m : ℕ} (h : 0 < H) (e : H ≤ m) :
    renewalCheck P H m := by
  have c := cost_bounds h
  have a : (H:ℝ) ≤ m := Nat.cast_le.mpr e
  have b := Nat.cast_nonneg (α:=ℝ) m
  exact ⟨(unbiased _ c b a (meas_obs _) ((obs_lp P H).integrable one_le_two)).2.trans
      (obs_mean P H),
    (unbiased _ c b a (meas_proxy _) ((proxy_lp P H).integrable one_le_two)).2.trans
      (proxy_mean P h),renewal_mass _ c b⟩

theorem renewal540 :
    Fintype.card (Fin 5 × Fin 27 × Fin 4) = 540 ∧
    ∀ (i : Fin 5) (b : Fin 27) (j : Fin 4),
      renewalCheck (baseLaw i) (cutoff (oldCap j) (b.val+1)) (b.val+1) := by
  refine ⟨by simp,fun i b j => renewal _ ?_ (cutoff_le _ _)⟩
  fin_cases j <;> simp [oldCap,cutoff]

theorem law4 {m : ℕ} (hm : 2 ≤ m) : lowerMean (some m) (baseLaw 4) = 1/2 := by
  rw [lowerMean,baseLaw,integral_map (measurable_of_countable _).aemeasurable
    (measurable_visible _).aestronglyMeasurable,PMF.integral_eq_sum]
  have e (i : Fin 10) : visibleY (some m) (synthetic 4 i) = if i.val < 5 then 1 else 0 := by
    by_cases h : i.val < 5
    · have q : synthetic 4 i = (2,1) := if_pos h
      simp [q,visibleY,visible,outcome,hm,h]
    · have q : synthetic 4 i = (4,0) := if_neg h
      simp [q,visibleY,visible,outcome,h]
  simp_rw [e]
  norm_num [Fin.sum_univ_succ,ticket]

theorem four_means : ∀ m ∈ [4,8,16,24], (∫ w, raw m m w ∂dataLaw (baseLaw 4)) = 1/2 := by
  intro m hm
  have e : 2 ≤ m := by simp at hm; omega
  exact (renewal (baseLaw 4) (by omega : 0 < m) le_rfl).1.trans (law4 e)

end Audit

end
end FirstBatch.V
