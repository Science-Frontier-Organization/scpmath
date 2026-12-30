import FirstBatch.IV.WindowScale
import FirstBatch.IV.ClockSampling
import FirstBatch.IV.Adder

namespace FirstBatch.IV.Revised
open Finset Filter Topology
open scoped Classical
noncomputable section

/-! §2.5. Counts at the actual coupling horizon, the standard deviation
on the fourth-root scale and the clock of the limiting process. -/
open Real MeasureTheory Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b : ℕ} {μ v : ℝ}

theorem counts (h : Process P A volume) (b n : ℕ) :
    (slots b n).card = b*n ∧
    expectedSize P A (clock b (n+1)) = 2 * (b:ℝ) * (n+1) := by
  rw [card_slots,mul_comm n b,h.expectedSize_eq (clock_nonneg _ _),clock_sq,Nat.cast_succ]
  exact ⟨rfl,by ring⟩

theorem sd_scale (h : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) :
    Tendsto (fun n : ℕ => √(V P A (clock b (n+1))) / fourthRoot n) atTop
      (𝓝 (volatility b v)) ∧ 0 < volatility b v := by
  obtain ⟨_,_,hs,_,_,hv⟩ := h.window_scales r
  refine ⟨?_,volatility_pos hb hv⟩
  have ht : Tendsto (fun n : ℕ => clock b (n+1)) atTop atTop :=
    (travel_tendsto hb).comp (tendsto_add_atTop_nat 1)
  have a := ((hs.comp ht).mul_const (√(speed b))).mul forwardScale_limit
  rw [mul_one,← Real.sqrt_mul hv.le] at a
  apply a.congr
  intro n
  have sp := speed_pos hb
  simp only [Function.comp_apply,forwardScale]
  have k : √(clock b (n+1)) = √(speed b) * fourthRoot ((n:ℝ)+1) := by
    change √(speed b * √((n+1:ℕ):ℝ)) = _
    rw [Nat.cast_succ,Real.sqrt_mul sp.le]
    rfl
  rw [k]
  have hf : 0 < fourthRoot ((n:ℝ)+1) := by unfold fourthRoot; positivity
  rw [mul_div_assoc',mul_assoc, div_mul_cancel₀ _ (by positivity : √(speed b) * fourthRoot ((n:ℝ)+1) ≠ 0)]

theorem time_change (hb : 0 < b) :
    TendstoUniformlyOn (fun n : ℕ => fun t : ℝ =>
      clock b (⌊(n:ℝ)*t⌋₊ + 1) / clock b (n+1)) Real.sqrt atTop Grid.interval := by
  simp_rw [equation61 hb]
  exact sn_limit

#print axioms counts
#print axioms sd_scale
#print axioms time_change
end
end FirstBatch.IV.Revised
