import FirstBatch.IV.CouplingSmall
import FirstBatch.IV.ClockRead

/-! # Direct transfer of the Poisson limit through a simultaneous coupling

This proof of (1.4) starts with the real-clock limit in (6.4). It works
with any family of couplings satisfying Proposition 5.1, including those
whose Poisson marginal is a prescribed realization.
-/

open MeasureTheory Filter Topology

namespace FirstBatch.IV

noncomputable section
open ClockGrid Poisson

variable {Ω Γ : Type*} {b n : ℕ} {μ v t : ℝ} {A : ℕ → Ω → Cloud}

lemma clock_scaled (A : ℕ → Ω → Cloud) (_hb : 0 < b) (hv : 0 < v) (μ : ℝ) (n : ℕ)
    (ω : Ω) (ht : t ∈ Grid.interval) :
    clockRead A μ v b forwardScale n ω t =
      (F A ω (clock b (⌊(n:ℝ)*t⌋₊+1)) - μ*clock b (⌊(n:ℝ)*t⌋₊+1)) /
        (volatility b v * fourthRoot n) := by
  have hp := fourthRoot_pos (show (0:ℝ) < n+1 by positivity)
  rw [clockRead_eq _ _ _ _ _ _ _ ht,equation65 hv,forwardScale,div_mul_div_comm]
  rw [mul_comm (fourthRoot ((n:ℝ)+1)),← mul_assoc (fourthRoot n),
    mul_div_mul_right _ _ hp.ne',mul_comm (fourthRoot n)]

theorem equation69 (A : ℕ → Ω → Cloud) (hb : 0 < b) (hv : 0 < v) (μ : ℝ) (n : ℕ)
    (w : Sample b × Ω) (ht : t ∈ Grid.interval) :
    mainPath (history w.1) (drift b μ) (volatility b v) n t =
      (L (history w.1) ⌊(n:ℝ)*t⌋₊ - F A w.2 (clock b (⌊(n:ℝ)*t⌋₊+1))) /
        (volatility b v * fourthRoot n) +
      clockRead A μ v b forwardScale n w.2 t +
      (μ*clock b (⌊(n:ℝ)*t⌋₊+1) - drift b μ * Real.sqrt (n*t)) /
        (volatility b v * fourthRoot n) := by
  rw [clock_scaled A hb hv _ _ _ ht,mainPath,← add_div,← add_div]
  ring

theorem forward_error (hμ : 0 ≤ μ) (hv : 0 < v) (hb : 0 < b)
    {w : Sample b × Ω} (hw : w ∉ UniformCouplings.except b n A) (ht : t ∈ Grid.interval) :
    |mainPath (history w.1) (drift b μ) (volatility b v) n t -
      clockRead A μ v b forwardScale n w.2 t| ≤ loss b n μ v := by
  have he := le_prefixMax (fun i => |L (history w.1) i - F A w.2 (clock b (i+1))|)
    (div_floor_le n ht)
  have hu : discrepancy b n A w ≤ ell n ^ 6 := le_of_not_ge hw
  have hc := equation67 hμ b n ht
  have hd : drift b μ ≤ μ*tolerance b :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hμ
  have hs : 0 ≤ volatility b v * fourthRoot n :=
    mul_nonneg (volatility_pos hb hv).le (Real.sqrt_nonneg _)
  rw [equation69 A hb hv _ _ _ ht,add_right_comm,add_sub_cancel_right,
    ← add_div,abs_div,abs_of_nonneg hs]
  refine div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) hs
  rw [abs_of_nonneg hc.1]
  exact add_le_add (he.trans hu) (hc.2.trans hd)

variable [MeasurableSpace Ω] [MeasurableSpace Γ] {P : Measure Ω} {Q : Measure Γ}
    {B : Γ → Trajectory} {T : ℕ → Measure (Sample b × Ω)}

theorem UniformCouplings.transfer (h : UniformCouplings b P A T)
    (p : Process P A volume) (hμ : 0 ≤ μ) (hv : 0 < v) (hb : 0 < b)
    (hc : PathLimit Grid.interval atTop (fun _ : ℕ => P)
      (clockRead A μ v b forwardScale) Q (fun ω => sqrtLimit (B ω))) :
    PathLimit Grid.interval atTop (fun _ : ℕ => pointerLaw b)
      (fun n ω => mainPath (history ω) (drift b μ) (volatility b v) n)
      Q (fun ω => sqrtLimit (B ω)) := by
  have hs : PathLimit Grid.interval atTop T
      (fun n w => clockRead A μ v b forwardScale n w.2) Q (fun ω => sqrtLimit (B ω)) := by
    apply hc.congr_law
    intro n E he
    exact ((h.1 n).2.2.measure_preimage (p.clockRead_event _ _ _ _ _ he)).symm
  have hx : PathLimit Grid.interval atTop T
      (fun n w => mainPath (history w.1) (drift b μ) (volatility b v) n)
      Q (fun ω => sqrtLimit (B ω)) := by
    apply hs.transfer _ h.except_limit
    refine ae_of_all _ (fun ω ε hε => ⟨ε/2,half_pos hε,?_⟩)
    filter_upwards [(loss_tendsto b μ v).eventually (gt_mem_nhds (half_pos hε))]
      with n hn w hw hw' t ht
    refine (abs_sub_le _ (clockRead A μ v b forwardScale n w.2 t) _).trans_lt ?_
    exact (add_lt_add ((forward_error hμ hv hb hw ht).trans_lt hn)
      (hw' t ht)).trans_eq (add_halves ε)
  apply hx.congr_law
  intro n E he
  exact (h.1 n).2.1.measure_preimage (mainPath_measurable b n _ _ he).nullMeasurableSet

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Poisson.Process.direct_forward (p : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) (hB : StandardBrownian Q B 1) :
    ForwardLaw b (drift b μ) (volatility b v) hB := by
  have g := p.rates_iff.mp r
  obtain ⟨T,hT⟩ := p.proposition51 hb
  apply forward_of_uniform hb g hB
  exact hT.transfer p g.strict.1.le g.strict.2.2 hb
    (p.clock_limit g hB hb forwardScale_limit)

end
end FirstBatch.IV
