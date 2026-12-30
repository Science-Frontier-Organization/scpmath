import FirstBatch.IV.LevelStats
import FirstBatch.IV.TailMoments

/-! # The original process has a polylogarithmic mean error and bounded normalized moments -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid Slot

variable {b n k : ℕ} {μ v : ℝ} {P : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)}

lemma Coupling.terminal (hc : Coupling n (rangeLimit b n) P Q) (f : ℝ → ℝ) :
    Q.avg (fun z => f (L (path z.x) n)) = ∫ ω, f (L (history ω) n) ∂pointerLaw b :=
  hc.discrete (fun g => f (g n)) (fun _ _ e => congrArg f (e n le_rfl))

lemma mean_error (hb : 0 < b) (h : Absolute μ v) :
    Bound logScale 5 (fun n => |(∫ ω, L (history ω) n ∂pointerLaw b) - center b n μ|) := by
  have hu := (total_bound b 1).add (Bound.const _ _ (centerCost_nonneg b h.strict.1))
  refine hu.of_le (fun _ => abs_nonneg _) (fun n => ?_)
  obtain ⟨P,Q,hc⟩ := coupling_exists hb n (rangeLimit b n)
  have h₁ : |Q.avg (fun z => L (path z.x) n) - Q.avg (fun z => observed b n z.fine n)| ≤
      Q.avg (totalError n (rangeLimit b n)) := by
    rw [← FiniteLaw.avg_sub]
    exact (Q.abs_avg_le _).trans (Q.avg_mono fun z hz =>
      all_prefix hb (rangeLimit_nonneg _ _) (hc.support z hz) le_rfl)
  have h₂ := hc.total_moment hb (show 0 < (1:ℕ) by decide)
  simp only [pow_one] at h₂
  rw [hc.grid (fun S => observed b n S n),hc.terminal (fun x => x)] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add (h₁.trans h₂) (obs_mean h b n))

lemma obs_moments (h : Absolute μ v) (b k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (fineLaw b n).avg (fun S => |observed b n S n - center b n μ|^k) ≤
      C * (fourthRoot n)^k := by
  obtain ⟨C,hC,hc⟩ := level_moments h b k
  refine ⟨C+C,add_nonneg hC hC,fun n hn => ?_⟩
  obtain ⟨i,j,hi,hj,hl,hr⟩ := bracket b n (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  simp only [mul_one,Nat.floor_natCast] at hl hr
  have he (S : Config) (_ : S ∈ (fineLaw b n).atoms) :
      |observed b n S n - center b n μ|^k ≤
        |level b n S i - center b n μ|^k + |level b n S j - center b n μ|^k := by
    have h₁ : level b n S i ≤ observed b n S n :=
      logPacks_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _) (window_mono le_rfl hl))
    have h₂ : observed b n S n ≤ level b n S j :=
      logPacks_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _) (window_mono le_rfl hr))
    rcases le_total (observed b n S n) (center b n μ) with h'|h'
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h'))]
        linarith) _
    · apply le_add_of_nonneg_of_le (by positivity)
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonneg (sub_nonneg.mpr (h'.trans h₂))]
        linarith) _
  refine ((fineLaw b n).avg_mono he).trans ?_
  rw [FiniteLaw.avg_add,add_mul]
  exact add_le_add (hc n hn _ hi) (hc n hn _ hj)

lemma error_scale (b k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      totalBound b n (depth n) k ≤ C * (fourthRoot n)^k := by
  obtain ⟨A,hA,h⟩ := total_bound b k
  obtain ⟨B,hB,h'⟩ := ell_uniform
  refine ⟨A*B^k,by positivity,fun n hn => ?_⟩
  refine (h n).2.trans ?_
  rw [pow_mul,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (ell_pos n).le _) (h' n hn) k) hA

lemma discrete_moments (hb : 0 < b) (h : Absolute μ v) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (∫ ω, |L (history ω) n - center b n μ|^k ∂pointerLaw b) ≤ C * (fourthRoot n)^k := by
  obtain ⟨A,hA,ha⟩ := error_scale b k
  obtain ⟨B,hB,hb'⟩ := obs_moments h b k
  refine ⟨2^k*(A+B),by positivity,fun n hn => ?_⟩
  obtain ⟨P,Q,hc⟩ := coupling_exists hb n (rangeLimit b n)
  have h₁ := (hc.total_moment hb hk).trans (ha n hn)
  have h₂ := (hc.grid (fun S => |observed b n S n - center b n μ|^k)).trans_le (hb' n hn)
  have h₃ := moment_add (fun z : Joint b => totalError_nonneg n (rangeLimit b n) z)
    (fun z : Joint b => abs_nonneg (observed b n z.fine n - center b n μ)) h₁ h₂
  rw [combine,← add_mul,← mul_assoc] at h₃
  rw [← hc.terminal (fun x => |x-center b n μ|^k)]
  refine (Q.avg_mono ?_).trans h₃
  intro z hz
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le _ (observed b n z.fine n) _).trans
    (add_le_add (all_prefix hb (rangeLimit_nonneg _ _) (hc.support z hz) le_rfl) le_rfl)) _

theorem log_bounds (hb : 0 < b) (h : Absolute μ v) :
    LogMomentBounds b (drift b μ) (volatility b v) := by
  intro k
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,zero_le_one,fun n _ => by simp⟩
  obtain ⟨C,hC,hc⟩ := discrete_moments hb h hk
  have hv := volatility_pos hb h.strict.2.2
  refine ⟨C / (volatility b v)^k,by positivity,fun n hn => ?_⟩
  have hp := fourthRoot_pos (by positivity : 0 < (n:ℝ))
  simp_rw [mainPath_one,abs_div,abs_of_pos (mul_pos hv hp),div_pow]
  rw [integral_div,mul_pow]
  refine (div_le_div_of_nonneg_right (hc n hn) (by positivity)).trans ?_
  exact le_of_eq (mul_div_mul_right _ _ (pow_pos hp k).ne')

end
end FirstBatch.IV.ClockGrid
