import FirstBatch.IV.CLTRosenthal
import Mathlib.Analysis.Convex.Integral

/-! # IV Appendix A.2. Removing the centering assumption -/

namespace FirstBatch.IV.Rosenthal
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {H : ι → Ω → ℝ} {m k j : ℕ}

lemma shift (hx : MemLp X (k:ℝ≥0∞) P) (c : ℝ) :
    moment P k (fun ω => X ω+c) ≤ 2^(k-1) * (moment P k X + |c|^k) := by
  have hi := power_integrable hx le_rfl
  have hj := power_integrable (hx.add (memLp_const c)) le_rfl
  have h := integral_mono hj
    ((hi.add (integrable_const (|c|^k))).const_mul ((2:ℝ)^(k-1))) (fun ω =>
      (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (X ω) c) k).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) k))
  simpa [moment,integral_const_mul,integral_add hi (integrable_const _)] using h

def center (P : Measure Ω) (X : Ω → ℝ) (ω : Ω) := X ω - ∫ ω, X ω ∂P

lemma centered_moment (hk : 0 < k) (hx : MemLp X (k:ℝ≥0∞) P) :
    moment P k (center P X) ≤ 2^k * moment P k X := by
  have hs := hx.integrable (by exact_mod_cast hk)
  have he : |∫ ω, X ω ∂P|^k ≤ moment P k X :=
    (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs k).trans
      ((convexOn_pow (𝕜:=ℝ) k).map_integral_le
        (continuous_id.pow k).continuousOn isClosed_Ici
        (ae_of_all P fun ω => abs_nonneg (X ω)) hs.abs (power_integrable hx le_rfl))
  have ht := shift hx (-(∫ ω, X ω ∂P))
  rw [abs_neg] at ht
  unfold center
  simp only [sub_eq_add_neg]
  refine ht.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans_eq ?_)
  rw [← two_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel hk]

lemma uncentered (s : Finset ι) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun H P) (hk : 2 ≤ k)
    (hp : ∀ i ∈ s, Integrable (fun ω => |H i ω|^k) P) :
    Integrable (fun ω => |∑ i ∈ s, H i ω|^k) P ∧
    (∫ ω, |∑ i ∈ s, H i ω|^k ∂P) ≤ 2^(k-1) *
      (constant k * ((∑ i ∈ s, ∫ ω, (H i ω - ∫ y, H i y ∂P)^2 ∂P)^((k:ℝ)/2) +
        2^k * ∑ i ∈ s, ∫ ω, |H i ω|^k ∂P) +
        |∑ i ∈ s, ∫ ω, H i ω ∂P|^k) := by
  let Y := fun i => center P (H i)
  have h₀ : 0 < k := by omega
  have hx i (e : i ∈ s) := signed_memLp (mh i) h₀ (hp i e)
  have hy i (e : i ∈ s) : MemLp (Y i) (k:ℝ≥0∞) P :=
    (hx i e).sub (memLp_const (∫ ω, H i ω ∂P))
  have my i : Measurable (Y i) := (mh i).sub_const _
  have iy : iIndepFun Y P :=
    hi.comp (fun i z => z - ∫ ω, H i ω ∂P) (fun _ => measurable_id.sub_const _)
  have hz i (e : i ∈ s) : ∫ ω, Y i ω ∂P = 0 := by
    have hx' := (hx i e).integrable (by exact_mod_cast h₀)
    simp [Y,center,integral_sub hx' (integrable_const _)]
  obtain ⟨_,_,hb⟩ := appendixA2 s my iy hz hk
    (fun i e => power_integrable (hy i e) le_rfl)
  have hc : (∑ i ∈ s, ∫ ω, |Y i ω|^k ∂P) ≤ 2^k * ∑ i ∈ s, ∫ ω, |H i ω|^k ∂P := by
    rw [mul_sum]
    exact sum_le_sum fun i e => centered_moment h₀ (hx i e)
  have hd := shift (memLp_finset_sum s hy) (∑ i ∈ s, ∫ ω, H i ω ∂P)
  have e : (fun ω => (∑ i ∈ s, Y i ω) + (∑ i ∈ s, ∫ ω, H i ω ∂P)) =
      (fun ω => ∑ i ∈ s, H i ω) := by
    funext ω
    simp [Y,center,sum_sub_distrib]
  rw [e] at hd
  refine ⟨power_integrable (memLp_finset_sum s hx) le_rfl,hd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (hb.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (constant_nonneg k))) le_rfl)
    (by positivity)

#print axioms uncentered

end
end FirstBatch.IV.Rosenthal
