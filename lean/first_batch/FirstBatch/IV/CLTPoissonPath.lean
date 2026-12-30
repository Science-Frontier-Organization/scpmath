import FirstBatch.IV.CLTJ1
import FirstBatch.IV.ContinuousModel

/-! # IV §4. Real horizons, crossed intervals, and the right-continuous version -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {T t : ℝ}

/-- Equation (4.1) with the linear centering retained at noninteger times. -/
def Y (A : ℕ → Ω → Cloud) (μ v T : ℝ) (ω : Ω) : Trajectory := fun t =>
  (F A ω (T*t) - μ*(T*t)) / Real.sqrt (v*T)

/-- Observe F at integer physical times with the centering sampled on that grid. -/
def integerY (A : ℕ → Ω → Cloud) (μ v : ℝ) (n : ℕ) (ω : Ω) : Trajectory := fun t =>
  (F A ω (meshTime n t) - μ*(meshTime n t)) / Real.sqrt (v*n)

lemma window_right (S : Cloud) (s t : ℝ) :
    ∀ᶠ x in 𝓝[≥] t, windowPoints s x S = windowPoints s t S := by
  have ev : ∀ᶠ x in 𝓝[≥] t, ∀ p ∈ S, p.2 ≤ x ↔ p.2 ≤ t := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    rcases le_or_gt p.2 t with h|h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact iff_of_true (h.trans hx) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
      exact iff_of_false (not_le_of_gt hx) (not_le_of_gt h)
  filter_upwards [ev] with x h
  unfold windowPoints
  exact filter_congr fun p hp => by rw [h p hp]

lemma F_right (h : coherent A ω) (t : ℝ) :
    ContinuousWithinAt (F A ω) (Set.Ici t) t := by
  obtain ⟨L,hL⟩ := exists_nat_gt t
  have e : F A ω =ᶠ[𝓝[≥] t] fun _ => F A ω t := by
    filter_upwards [window_right (A L ω) 0 t,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL)] with x hw hx
    rw [F,F,logZ_window h (show x < L from hx),logZ_window h hL,hw]
  exact tendsto_const_nhds.congr' e.symm

lemma Y_cadlag (h : coherent A ω) (hT : 0 ≤ T) (μ v : ℝ) :
    CadlagOnUnit (Y A μ v T ω) := by
  let f := fun t => F A ω (T*t)
  have hf : Monotone f := fun _ _ ht => F_mono h (mul_le_mul_of_nonneg_left ht hT)
  apply cadlag_center hf _ (g := fun t => μ*(T*t)) (by fun_prop)
  intro t _
  have hc : ContinuousWithinAt (fun x => T*x) (Set.Ici t) t :=
    continuousWithinAt_const.mul continuousWithinAt_id
  exact (F_right h _).comp hc
    (fun _ hu => mul_le_mul_of_nonneg_left hu hT)

lemma Y_zero (A : ℕ → Ω → Cloud) (μ v T : ℝ) (ω : Ω) : Y A μ v T ω 0 = 0 := by
  have e : windowPoints 0 0 (A (⌈(0:ℝ)⌉₊+1) ω) = ∅ := by
    ext p
    simp only [windowPoints,mem_filter,Finset.not_mem_empty,iff_false]
    rintro ⟨_,a,b,c⟩
    linarith
  simp only [Y,mul_zero,F,logZ,Z,e]
  simp


end
end FirstBatch.IV.Poisson
