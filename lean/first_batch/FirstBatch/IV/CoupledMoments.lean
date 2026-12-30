import FirstBatch.IV.DirectMoments

/-! # The endpoint moment transfer, (6.10) to (6.11) -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : ℕ → Ω → Cloud} {b n k : ℕ} {μ v p : ℝ}
  {T : ℕ → Measure (Sample b × Ω)}

lemma terminal_shift (hμ : 0 ≤ μ) (b n : ℕ) :
    |μ*clock b (n+1) - center b n μ| ≤ drift b μ := by
  have he := equation67 hμ b n (show (1:ℝ) ∈ Grid.interval from ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one,Nat.floor_natCast] at he
  rw [center,abs_of_nonneg he.1]
  exact he.2

theorem UniformCouplings.terminal_norm (h : UniformCouplings b P A T)
    (a : Process P A volume) (hμ : 0 ≤ μ) (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun ω => L (history ω) n - center b n μ) (ENNReal.ofReal p) (pointerLaw b) ≤
      eLpNorm (discrepancy b n A) (ENNReal.ofReal p) (T n) +
      eLpNorm (fun ω => F A ω (clock b (n+1)) - μ*clock b (n+1)) (ENNReal.ofReal p) P +
      ENNReal.ofReal (drift b μ) := by
  obtain ⟨iT,hf,hs⟩ := h.1 n
  have hd := discrepancy_ae a hs n
  let Y := fun ω => F A ω (clock b (n+1)) - μ*clock b (n+1)
  have hy : AEMeasurable Y P := (a.F_coord _).sub_const _
  have hm := hy.norm.comp_quasiMeasurePreserving hs.quasiMeasurePreserving
  have hg : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hu := eLpNorm_add_le hd.aestronglyMeasurable hm.aestronglyMeasurable hg
  rw [eLpNorm_comp_measurePreserving hy.norm.aestronglyMeasurable hs,eLpNorm_norm] at hu
  rw [← eLpNorm_comp_measurePreserving
    ((measurable_L b n).sub_const (center b n μ)).aestronglyMeasurable hf]
  refine (norm_abs_dom (hd.add hm) hp (show 0 ≤ drift b μ from mul_nonneg hμ (speed_nonneg _))
    ?_).trans (add_le_add hu le_rfl)
  intro w
  have hv := le_prefixMax (fun i => |L (history w.1) i - F A w.2 (clock b (i+1))|)
    (le_refl n)
  change |L (history w.1) n - center b n μ| ≤ discrepancy b n A w + ‖Y w.2‖ + drift b μ
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ (μ*clock b (n+1)) _).trans
    (add_le_add ?_ (terminal_shift hμ b n))
  exact (abs_sub_le _ (F A w.2 (clock b (n+1))) _).trans (add_le_add hv le_rfl)

variable [IsProbabilityMeasure P]

theorem UniformCouplings.discrete_lp (h : UniformCouplings b P A T)
    (a : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) (hμ : 0 ≤ μ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      eLpNorm (fun ω => L (history ω) n - center b n μ) (ENNReal.ofReal p) (pointerLaw b)
        ≤ ENNReal.ofReal (C * fourthRoot n) := by
  obtain ⟨U,hU,hu⟩ := h.2 p hp
  obtain ⟨H,hH,hh⟩ := ell_uniform
  obtain ⟨V,hV,hv⟩ := a.direct_drift_lp r hp
  have hd : 0 ≤ drift b μ := mul_nonneg hμ (speed_nonneg _)
  refine ⟨U*H + V*Real.sqrt (speed b + tolerance b) + drift b μ,by positivity,fun n hn => ?_⟩
  refine (h.terminal_norm a hμ hp n).trans
    ((add_le_add (add_le_add (hu n).2 (hv _ (clock_one hb n))) le_rfl).trans ?_)
  have ht : Real.sqrt (clock b (n+1)) ≤ Real.sqrt (speed b + tolerance b) * fourthRoot n :=
    (Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_right zero_le_one) (horizon_ge b n))).trans
      (scale_level_le hn le_rfl)
  have hel := ell_pos n
  have hc : 0 ≤ U * ell n^5 := by positivity
  rw [← show ell n = 1+Real.log (n+2) from rfl,← ENNReal.ofReal_add hc (by positivity),← ENNReal.ofReal_add (add_nonneg hc (by positivity)) hd]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul,add_mul,mul_assoc,mul_assoc V]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hh n hn) hU)
    (mul_le_mul_of_nonneg_left ht hV)) (le_mul_of_one_le_right hd (fourthRoot_ge_one hn))

/-- Equation (6.11) from any coupling satisfying Proposition 5.1.
In fact each positive integer order is covered, not only even orders. -/
theorem UniformCouplings.equation611 (h : UniformCouplings b P A T)
    (a : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) (hμ : 0 ≤ μ) (hv : 0 < v) :
    LogMomentBounds b (drift b μ) (volatility b v) := by
  intro k
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,zero_le_one,fun _ _ => by simp⟩
  obtain ⟨C,hC,hg⟩ := h.discrete_lp a r hb hμ (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  rw [ENNReal.ofReal_natCast] at hg
  have hs := volatility_pos hb hv
  refine ⟨C^k / (volatility b v)^k,by positivity,fun n hn => ?_⟩
  have hu := fourthRoot_pos (show (0:ℝ) < n by positivity)
  have he := (integral_abs_pow_of_norm hk
    ((measurable_L b n).sub_const _).aemeasurable (by positivity) (hg n hn)).2
  simp_rw [mainPath_one,abs_div,abs_of_pos (mul_pos hs hu),div_pow]
  rw [integral_div,mul_pow]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_pow,mul_div_mul_right _ _ (pow_pos hu k).ne']

end
end FirstBatch.IV
