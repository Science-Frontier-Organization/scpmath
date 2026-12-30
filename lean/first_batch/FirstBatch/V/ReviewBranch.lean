import FirstBatch.V.AuditSynthetic
import FirstBatch.V.Truncation

/-! # Appendix B. Enumerate every patience value and synthetic ticket -/

namespace FirstBatch.V.Audit
open MeasureTheory Finset Real
open scoped Classical unitInterval
noncomputable section

def atom (H k : ℕ) : ℝ :=
  if k = H then (√(k:ℝ))⁻¹ else (√(k:ℝ))⁻¹ - (√((k:ℝ)+1))⁻¹

theorem patience_enum {H : ℕ} (h : 0 < H) (f : ℕ → ℝ) :
    (∫ u : I, f (patience H u)) = ∑ k ∈ Icc 1 H, atom H k * f k := by
  let E (k : ℕ) := {u | patience H u = k}
  have m (k) : MeasurableSet (E k) := meas_patience _ (measurableSet_singleton _)
  have e : (fun u => f (patience H u)) =
      fun u => ∑ k ∈ Icc 1 H, (E k).indicator (fun _ => f k) u := by
    funext u
    rw [sum_eq_single_of_mem (patience H u) (mem_Icc.mpr ⟨patience_pos h u,patience_le H u⟩)]
    · simp [Set.indicator,E]
    · intro k _ ne
      simp [Set.indicator,E,Ne.symm ne]
  rw [e,integral_finset_sum _ (fun k _ => (integrable_const _).indicator (m k))]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_indicator_const _ (m k),smul_eq_mul]
  congr 1
  rcases (mem_Icc.mp hk).2.eq_or_lt with rfl|hl
  · rw [atom,if_pos rfl]
    exact last_atom h
  · rw [atom,if_neg hl.ne]
    exact patience_atom (mem_Icc.mp hk).1 hl

def branch (i : Fin 5) (H : ℕ) (f : Case → ℕ → ℝ) :=
  ∑ j : Fin 10, (1:ℝ)/10 * ∑ k ∈ Icc 1 H, atom H k * f (synthetic i j) k

theorem branch_expectation (i : Fin 5) {H : ℕ} (h : 0 < H) (f : Case → ℕ → ℝ)
    {g : Trial → ℝ} (mg : Measurable g) (ig : Integrable g (experiment (baseLaw i)))
    (he : ∀ x, g x = f x.1 (patience H x.2)) :
    branch i H f = ∫ x, g x ∂experiment (baseLaw i) := by
  have m : Measurable (fun x : Case => ∫ u : I, g (x,u)) :=
    mg.stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_prod _ ig,baseLaw,integral_map (measurable_of_countable _).aemeasurable
    m.aestronglyMeasurable,PMF.integral_eq_sum]
  apply sum_congr rfl
  intro j _
  simp only [ticket,PMF.ofFintype_apply,ENNReal.toReal_ofReal
    (by norm_num : (0:ℝ) ≤ 1/10),smul_eq_mul,he,patience_enum h]

def branchX (x : Case) (k : ℕ) : ℝ := billed x.1 k
def branchZ (x : Case) (k : ℕ) : ℝ := if hit x.1 k then √(x.1:ℝ)*outcome x else 0
def branchJ (H : ℕ) (x : Case) (k : ℕ) : ℝ := if H ≤ k ∧ ¬ hit x.1 H then √(H:ℝ) else 0

def allBranches (i : Fin 5) (H : ℕ) :=
  let P := baseLaw i
  let a := half H (marginal P)
  branch i H (fun _ _ => 1) = 1 ∧
  branch i H branchX = (∫ x, series (billed x.1 H) ∂P) ∧
  branch i H branchZ = lowerMean (some H) P ∧
  branch i H (branchJ H) = mass (some H) (marginal P) ∧
  a ≤ branch i H branchX ∧ branch i H branchX ≤ 2*a ∧
  branch i H (fun x k => branchZ x k ^ 2) ≤ a ∧
  branch i H (fun x k => branchJ H x k ^ 2) ≤ a

theorem enumerate_branches (i : Fin 5) {H : ℕ} (h : 0 < H) : allBranches i H := by
  let P := baseLaw i
  have norm := branch_expectation i h (fun _ _ => 1) measurable_const (integrable_const (1:ℝ))
    (fun _ => rfl)
  have ex := branch_expectation i h branchX (meas_cost H) (cost_int P h) (fun _ => rfl)
  have ez := branch_expectation i h branchZ (meas_obs H)
    ((obs_lp P H).integrable one_le_two) (fun _ => rfl)
  have ej := branch_expectation i h (branchJ H) (meas_proxy H)
    ((proxy_lp P H).integrable one_le_two) (fun _ => rfl)
  have ez₂ := branch_expectation i h (fun x k => branchZ x k ^ 2) ((meas_obs H).pow_const 2)
    (obs_lp P H).integrable_sq (fun _ => rfl)
  have ej₂ := branch_expectation i h (fun x k => branchJ H x k ^ 2) ((meas_proxy H).pow_const 2)
    (proxy_lp P H).integrable_sq (fun _ => rfl)
  unfold allBranches
  dsimp only
  rw [norm,ex,ez,ej,ez₂,ej₂]
  refine ⟨by simp,?_,obs_mean _ _,proxy_mean _ h,(mean_cost _ h).1,(mean_cost _ h).2,
    obs_second _ _,proxy_second _ h⟩
  rw [integral_prod _ (cost_int P h)]
  simp only [cond_cost,P]

theorem enumerate325 (i : Fin 5) (j : Fin 65) : allBranches i (j.val+1) :=
  enumerate_branches i (Nat.succ_pos _)

end
end FirstBatch.V.Audit
