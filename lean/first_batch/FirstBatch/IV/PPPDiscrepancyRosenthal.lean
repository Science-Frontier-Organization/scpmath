import FirstBatch.IV.PPPDiscrepancyMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # A moment inequality for sums of independent nonnegative variables

Equation (5.17) follows from a stronger two-term estimate. Splitting off
one variable at a time in the expansion S^k = ∑ Xᵢ S^(k-1) avoids any
assumption about the second moments at k = 1. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {k j : ℕ}

omit [IsProbabilityMeasure P] in
lemma positive_memLp {Y : Ω → ℝ} (mY : Measurable Y) (nY : ∀ ω, 0 ≤ Y ω)
    (hk : 0 < k) (hi : Integrable (fun ω => Y ω ^ k) P) :
    MemLp Y (k:ℝ≥0∞) P := by
  rw [← integrable_norm_rpow_iff mY.aestronglyMeasurable (by positivity) (by finiteness)]
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_of_nonneg (nY _)] using hi

lemma positive_power_integrable {Y : Ω → ℝ} (nY : ∀ ω, 0 ≤ Y ω)
    (hY : MemLp Y (k:ℝ≥0∞) P) (hj : j ≤ k) : Integrable (fun ω => Y ω ^ j) P := by
  by_cases hz : j = 0
  · simp [hz]
  have hm : MemLp Y (j:ℝ≥0∞) P := hY.mono_exponent (by exact_mod_cast hj)
  simpa only [Real.norm_of_nonneg (nY _)] using hm.integrable_norm_pow hz

lemma positive_recurrence (s : Finset ι) (mX : ∀ i, Measurable (X i))
    (nX : ∀ i ω, 0 ≤ X i ω) (hX : iIndepFun X P)
    (hi : ∀ i ∈ s, Integrable (fun ω => X i ω ^ (k+1)) P) :
    Integrable (fun ω => (∑ i ∈ s, X i ω) ^ (k+1)) P ∧
    Integrable (fun ω => (∑ i ∈ s, X i ω) ^ k) P ∧
    (∫ ω, (∑ i ∈ s, X i ω) ^ (k+1) ∂P) ≤ (2:ℝ)^k *
      ((∑ i ∈ s, ∫ ω, X i ω ∂P) * (∫ ω, (∑ i ∈ s, X i ω)^k ∂P) +
        ∑ i ∈ s, ∫ ω, X i ω ^ (k+1) ∂P) := by
  let S := fun ω => ∑ i ∈ s, X i ω
  let R := fun i ω => ∑ j ∈ s.erase i, X j ω
  let W := fun i ω => X i ω * R i ω ^ k + X i ω ^ (k+1)
  have nS (ω) : 0 ≤ S ω := sum_nonneg fun i _ => nX i ω
  have nR (i ω) : 0 ≤ R i ω := sum_nonneg fun j _ => nX j ω
  have hx i (h : i ∈ s) := positive_memLp (mX i) (nX i) (Nat.succ_pos _) (hi i h)
  have hg := memLp_finset_sum s hx
  have h₁ := positive_power_integrable nS hg le_rfl
  have h₂ := positive_power_integrable nS hg (Nat.le_succ _)
  have eq i (h : i ∈ s) (ω) : S ω = R i ω + X i ω :=
    (sum_erase_add _ _ h).symm
  have bd i (h : i ∈ s) : Integrable (W i) P ∧
      (∫ ω, W i ω ∂P) ≤ (∫ ω, X i ω ∂P) * (∫ ω, S ω^k ∂P) +
        (∫ ω, X i ω ^ (k+1) ∂P) := by
    have hR := memLp_finset_sum (s.erase i) (fun j hj => hx j (mem_of_mem_erase hj))
    have ir := positive_power_integrable (nR i) hR (Nat.le_succ _)
    have ix := (hx i h).integrable (by exact_mod_cast Nat.succ_pos k)
    have hri : IndepFun (X i) (R i) P := by
      simpa only [← sum_apply,R] using
        (hX.indepFun_finset_sum_of_not_mem mX (not_mem_erase i s)).symm
    have hri' : IndepFun (X i) (fun ω => R i ω ^ k) P :=
      hri.comp measurable_id (measurable_id.pow_const k)
    have iz : Integrable (fun ω => X i ω * R i ω^k) P := hri'.integrable_mul ix ir
    refine ⟨iz.add (hi i h),?_⟩
    unfold W
    rw [integral_add iz (hi i h),hri'.integral_mul' ix.1 ir.1]
    refine add_le_add ?_ le_rfl
    refine mul_le_mul_of_nonneg_left (integral_mono ir h₂ ?_) (integral_nonneg (nX i))
    intro ω
    exact pow_le_pow_left₀ (nR i ω) ((le_add_of_nonneg_right (nX i ω)).trans_eq
      (eq i h ω).symm) _
  have hp (ω) : S ω ^ (k+1) ≤ 2^k * ∑ i ∈ s, W i ω := by
    rw [pow_succ',show S ω * S ω^k = (∑ i ∈ s, X i ω) * S ω^k from rfl,
      sum_mul,mul_sum]
    refine sum_le_sum fun i h => ?_
    have h₀ := abs_add_pow_le (R i ω) (X i ω) k
    rw [← eq i h,abs_of_nonneg (nS ω),abs_of_nonneg (nR i ω),
      abs_of_nonneg (nX i ω)] at h₀
    refine (mul_le_mul_of_nonneg_left h₀ (nX i ω)).trans_eq ?_
    unfold W
    ring
  have hw i h := (bd i h).1
  refine ⟨h₁,h₂,(integral_mono h₁ ((integrable_finset_sum s hw).const_mul ((2:ℝ)^k)) hp).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hw,sum_mul,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i h => (bd i h).2) (by positivity)

def positiveConst (k : ℕ) : ℝ := ((2:ℝ)^k)^k + 2^k

lemma positiveConst_nonneg (k : ℕ) : 0 ≤ positiveConst k := by
  unfold positiveConst
  positivity

lemma scaled_power_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (k : ℕ) :
    c * x^k ≤ x^(k+1) + c^(k+1) := by
  rcases le_total c x with h | h
  · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right h
      (pow_nonneg hx k)).trans_eq (pow_succ' x k).symm) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx h k) hc).trans_eq (pow_succ' c k).symm)

theorem positive_sum_bound (s : Finset ι) (mX : ∀ i, Measurable (X i))
    (nX : ∀ i ω, 0 ≤ X i ω) (hX : iIndepFun X P) (hk : 0 < k)
    (hi : ∀ i ∈ s, Integrable (fun ω => X i ω ^ k) P) :
    Integrable (fun ω => (∑ i ∈ s, X i ω)^k) P ∧
    (∫ ω, (∑ i ∈ s, X i ω)^k ∂P) ≤ positiveConst k *
      ((∑ i ∈ s, ∫ ω, X i ω ∂P)^k + ∑ i ∈ s, ∫ ω, X i ω ^ k ∂P) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨h₁,h₂,h₃⟩ := positive_recurrence s mX nX hX hi
  let M := ∑ i ∈ s, ∫ ω, X i ω ∂P
  let c := (2:ℝ)^(a+1) * M
  have hm : 0 ≤ M := sum_nonneg fun i _ => integral_nonneg (nX i)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh := integral_mono (h₂.const_mul c) (h₁.add (integrable_const (c^(a+1))))
    (fun ω => scaled_power_le hc (sum_nonneg (s := s) fun i _ => nX i ω) a)
  simp only [Pi.add_apply,integral_const_mul,integral_add h₁ (integrable_const _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  rw [show c = (2:ℝ)^(a+1)*M from rfl,mul_pow] at hh
  have hn : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω^(a+1) ∂P :=
    sum_nonneg fun i _ => integral_nonneg fun ω => pow_nonneg (nX i ω) _
  refine ⟨h₁,?_⟩
  change _ ≤ positiveConst (a+1) * (M^(a+1) + _)
  unfold positiveConst
  unfold M at hm hh ⊢
  simp only [pow_succ (2:ℝ) a] at hh ⊢
  linarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ (2:ℝ)^a * 2) (a+1)) hn,
    mul_nonneg (by positivity : 0 ≤ (2:ℝ)^a * 2) (pow_nonneg hm (a+1))]

/-- The three-term bound (5.17) for independent nonnegative variables.
The preceding theorem also handles k = 1 without a second moment. -/
theorem eq517 (s : Finset ι) (mX : ∀ i, Measurable (X i))
    (nX : ∀ i ω, 0 ≤ X i ω) (hX : iIndepFun X P) (hk : 2 ≤ k)
    (hi : ∀ i ∈ s, Integrable (fun ω => X i ω ^ k) P) :
    Integrable (fun ω => (∑ i ∈ s, X i ω)^k) P ∧
    (∀ i ∈ s, Integrable (fun ω => X i ω ^ 2) P) ∧
    (∫ ω, (∑ i ∈ s, X i ω)^k ∂P) ≤ positiveConst k *
      ((∑ i ∈ s, ∫ ω, X i ω ∂P)^k +
        (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P)^((k:ℝ)/2) + ∑ i ∈ s, ∫ ω, X i ω ^ k ∂P) := by
  have hk' : 0 < k := by omega
  obtain ⟨ha,hb⟩ := positive_sum_bound s mX nX hX hk' hi
  refine ⟨ha,fun i h => positive_power_integrable (nX i)
    (positive_memLp (mX i) (nX i) hk' (hi i h)) hk,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right (Real.rpow_nonneg
      (sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _) _)) le_rfl)
    (positiveConst_nonneg _)

end
end FirstBatch.IV.Poisson.PPP
