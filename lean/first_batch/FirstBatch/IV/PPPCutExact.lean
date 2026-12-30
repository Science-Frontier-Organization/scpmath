import FirstBatch.IV.PPPCutSeries

/-! # Equation (3.13) and the direct proof of Lemma 3.1

No estimate on the defect is assumed. Its exponential and logarithmic
representations, the Poisson count estimates and Minkowski's inequality
give a uniform constant depending only on the real exponent p.
-/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real AddOne
open scoped Classical ENNReal
noncomputable section

lemma R_nonneg (s u t : ℝ) (C : Cloud) : 0 ≤ R s u t C :=
  sum_nonneg fun _ _ => div_nonneg (by positivity) (by positivity)

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {s u t p : ℝ} {N : ℕ}

lemma defect_log {ω : Ω} (h : coherent A ω) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N) :
    defect A ω s u t = Real.log (1 + R s u t (A N ω)) ∧
    0 ≤ defect A ω s u t ∧ defect A ω s u t ≤ R s u t (A N ω) := by
  have e := eq37_window h hs ht hn
  have l : defect A ω s u t = Real.log (1 + R s u t (A N ω)) := by
    rw [←e,Real.log_exp]
  have m := Real.add_one_le_exp (defect A ω s u t)
  exact ⟨l,by rw [l]; exact Real.log_nonneg (le_add_of_nonneg_right (R_nonneg ..)),by linarith⟩

variable [MeasurableSpace Ω] {P : Measure Ω} {ρ : Measure Plane}
  (h : Process P A ρ)

include h

theorem logZ_measurable_nonneg (h₀ : 0 ≤ s) (t : ℝ) :
    Measurable (fun ω => logZ A ω s t) :=
  (H_measurable h₀ (level_lt t)).comp (h.window_measurable (level t))

theorem cut_measurable (h₀ : 0 ≤ s) (hs : s ≤ u) (t : ℝ) :
    Measurable (fun ω => defect A ω s u t) :=
  ((logZ_measurable_nonneg h h₀ t).sub (logZ_measurable_nonneg h h₀ u)).sub
    (logZ_measurable_nonneg h (h₀.trans hs) t)

lemma clamp_logZ (s t : ℝ) :
    (fun ω => logZ A ω s t) =ᵐ[P] (fun ω => logZ A ω (max s 0) (max t 0)) := by
  filter_upwards [h.consistent,h.valid] with ω hc hv
  have hn := level_lt (max t 0)
  rw [logZ_window hc ((le_max_left t 0).trans_lt hn),logZ_window hc hn]
  congr 1
  ext z
  simp only [windowPoints,mem_filter]
  apply and_congr_right
  intro hz
  obtain ⟨a,b,_⟩ := hv _ _ hz
  have r := a.trans_lt b
  simp only [max_le_iff,and_iff_left a,le_max_iff,or_iff_left (not_le_of_gt r)]

lemma clamp_defect (s u t : ℝ) :
    (fun ω => defect A ω s u t) =ᵐ[P]
    (fun ω => defect A ω (max s 0) (max u 0) (max t 0)) := by
  filter_upwards [clamp_logZ h s t,clamp_logZ h s u,clamp_logZ h u t] with ω a b c
  simp only [defect,a,b,c]

variable [IsProbabilityMeasure P] (hr : Intensity ρ)
include hr

theorem eq313 (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N) (hp : 1 ≤ p) :
    eLpNorm (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ≤ normSeries P A N s u t p ∧
    normSeries P A N s u t p < ∞ := by
  have hp' := zero_lt_one.trans_le hp
  have q : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let f := fun k ω => term s u t (A N ω) k
  have m : ∀ k ∈ bins s u t, AEStronglyMeasurable (f k) P :=
    fun k hk => (measured_term h h₀ hs ht hn hk).aestronglyMeasurable
  refine ⟨?_,(series_bound h hr h₀ hs ht hn hp').trans_lt ENNReal.ofReal_lt_top⟩
  rw [series_finite]
  refine le_trans (eLpNorm_mono_ae_real ?_) (eLpNorm_sum_le m q)
  filter_upwards [h.consistent] with ω hc
  rw [Real.norm_of_nonneg (defect_log hc hs ht hn).2.1,Finset.sum_apply]
  exact defect_le_sum hc hs ht hn

theorem direct_nonnegative (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t) (hp : 1 ≤ p) :
    MemLp (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ∧
    eLpNorm (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (uniformBound p) := by
  have e := eq313 h hr h₀ hs ht (level_lt t) hp
  have ml := (cut_measurable h h₀ hs t).aestronglyMeasurable (μ := P)
  exact ⟨⟨ml,e.1.trans_lt e.2⟩,e.1.trans
    (series_bound h hr h₀ hs ht (level_lt t) (zero_lt_one.trans_le hp))⟩

/-- The process lives on the nonnegative quadrant. Clipping negative
endpoints to zero retains exactly the same admissible intervals. -/
theorem direct_lemma31 (hs : s ≤ u) (ht : u ≤ t) (hp : 1 ≤ p) :
    MemLp (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ∧
    eLpNorm (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (uniformBound p) := by
  have e := clamp_defect h s u t
  have g := direct_nonnegative h hr (le_max_right s 0) (max_le_max_right 0 hs)
    (max_le_max_right 0 ht) hp
  refine ⟨⟨g.1.1.congr e.symm,?_⟩,?_⟩
  · rw [eLpNorm_congr_ae e]
    exact g.1.2
  · rw [eLpNorm_congr_ae e]
    exact g.2

end
end FirstBatch.IV.Poisson.Cut
