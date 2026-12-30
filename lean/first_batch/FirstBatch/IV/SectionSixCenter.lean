import FirstBatch.IV.SectionSixVariance
import FirstBatch.IV.CoupledMean

/-! # The centered error in (6.21), for every coupling in Proposition 5.1 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

namespace Comparison

def rawVar (b n : ℕ) :=
  variance (fun ω : Sample b => L (history ω) n) (pointerLaw b)

def coupledLog (b n : ℕ) (w : Sample b × Ω) := L (history w.1) n

def coupledF (A : ℕ → Ω → Cloud) (b n : ℕ) (w : Sample b × Ω) :=
  F A w.2 (clock b (n+1))

def error (b n : ℕ) (A : ℕ → Ω → Cloud) (Q : Measure (Sample b × Ω)) :=
  centered Q (coupledLog b n - coupledF A b n)

lemma log_mem (b n : ℕ) : MemLp (fun ω : Sample b => L (history ω) n) 2 (pointerLaw b) :=
  (memLp_two_iff_integrable_sq (measurable_L b n).aestronglyMeasurable).mpr
    (adder_integrable b n (fun k => (Real.log k)^2))

lemma joint_moments (h : UniformCouplings b P A T) (p : Process P A volume) (n : ℕ) :
    MemLp (coupledLog b n) 2 (T n) ∧ variance (coupledLog b n) (T n) = rawVar b n ∧
    MemLp (coupledF A b n) 2 (T n) ∧ variance (coupledF A b n) (T n) = V P A (clock b (n+1)) := by
  obtain ⟨hT,h₁,h₂⟩ := h.1 n
  obtain ⟨a,d⟩ := transport h₁ (log_mem b n)
  exact ⟨a,d,transport h₂ (p.logZ_square le_rfl (clock b (n+1)))⟩

end Comparison
open Comparison

theorem UniformCouplings.equation621 (h : UniformCouplings b P A T)
    (p : Process P A volume) (n : ℕ) :
    centered (T n) (coupledLog b n) = centered (T n) (coupledF A b n) + error b n A (T n) ∧
    MemLp (error b n A (T n)) 2 (T n) ∧
    rawVar b n - V P A (clock b (n+1)) =
      variance (error b n A (T n)) (T n) + 2*cov (T n) (coupledF A b n) (error b n A (T n)) ∧
    |rawVar b n - V P A (clock b (n+1))| ≤
      norm₂ (T n) (error b n A (T n)) ^ 2 + 2*Real.sqrt (V P A (clock b (n+1))) *
        norm₂ (T n) (error b n A (T n)) := by
  letI := (h.1 n).1
  obtain ⟨x,e,y,g⟩ := joint_moments h p n
  rw [← e,← g]
  exact ⟨centered_sub x y,center_mem (x.sub y),identity x y,gap x y⟩

theorem UniformCouplings.centered_norm (h : UniformCouplings b P A T)
    (p : Process P A volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, norm₂ (T n) (error b n A (T n)) ≤ C * ell n ^ 5 := by
  obtain ⟨C,hC,hb⟩ := h.2 2 (by norm_num)
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨hT,_,hs⟩ := h.1 n
  obtain ⟨x,_,y,_⟩ := joint_moments h p n
  have e := x.sub y
  have u := ell_pos n
  have hx := integral_abs_pow_of_norm (k := 2) (C := C * ell n ^ 5) (by decide)
    (discrepancy_ae p hs n) (by positivity)
    (by simpa only [Nat.cast_ofNat,ENNReal.ofReal_ofNat] using (hb n).2)
  rw [error,norm₂_centered e,Real.sqrt_le_iff]
  refine ⟨by positivity,(variance_le_expectation_sq e.aestronglyMeasurable).trans
    ((integral_mono e.integrable_sq hx.1 ?_).trans hx.2)⟩
  intro w
  have hd : |coupledLog b n w - coupledF A b n w| ≤ discrepancy b n A w :=
    le_prefixMax (fun i => |L (history w.1) i - F A w.2 (clock b (i+1))|) (le_refl n)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

end
end FirstBatch.IV
