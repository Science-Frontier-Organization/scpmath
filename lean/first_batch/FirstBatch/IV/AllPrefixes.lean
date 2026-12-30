import FirstBatch.IV.LinkedMoment
import FirstBatch.IV.PPPProcess

/-! # Proposition 5.1 on the full pointer and continuous Poisson spaces

For each n one probability measure couples the two entire processes. The
same measure works for every real exponent p ≥ 1. The exponent on the
logarithm can be taken to be 5, independently of p and b.
-/

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section
open ClockGrid Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {b n k : ℕ}

lemma real_lp_of_nat {X : Ω → ℝ} {p D C : ℝ}
    (mx : AEMeasurable X P) (hn : ∀ ω, 0 ≤ X ω) (hp : 1 ≤ p)
    (hk : p ≤ k) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hi : Integrable (fun ω => X ω ^ k) P) (hb : (∫ ω, X ω ^ k ∂P) ≤ C * D^k) :
    MemLp X (ENNReal.ofReal p) P ∧
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C^((k:ℝ)⁻¹) * D) := by
  have hk' := (zero_lt_one.trans_le hp).trans_le hk
  have hk₀ : k ≠ 0 := by exact_mod_cast hk'.ne'
  have he : ENNReal.ofReal p ≤ ENNReal.ofReal (k:ℝ) := ENNReal.ofReal_le_ofReal hk
  have h₀ := ENNReal.ofReal_ne_zero_iff.mpr hk'
  have hm : MemLp X (ENNReal.ofReal (k:ℝ)) P := by
    rw [← integrable_norm_rpow_iff mx.aestronglyMeasurable h₀ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hk'.le]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),Real.rpow_natCast] using hi
  refine ⟨hm.mono_exponent he,(eLpNorm_le_eLpNorm_of_exponent_le he
    mx.aestronglyMeasurable).trans ?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm h₀ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hk'.le]
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (hn ω) _) hb
    (inv_nonneg.mpr hk'.le)).trans_eq ?_
  rw [Real.mul_rpow hC (pow_nonneg hD _),Real.pow_rpow_inv_natCast hD hk₀]

def ExactCoupling (b : ℕ) (P : Measure Ω) (T : Measure (Sample b × Ω)) :=
  IsProbabilityMeasure T ∧ MeasurePreserving Prod.fst T (pointerLaw b) ∧
    MeasurePreserving Prod.snd T P

def UniformCouplings (b : ℕ) (P : Measure Ω) (A : ℕ → Ω → Cloud)
    (T : ℕ → Measure (Sample b × Ω)) :=
  (∀ n, ExactCoupling b P (T n)) ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    MemLp (discrepancy b n A) (ENNReal.ofReal p) (T n) ∧
    eLpNorm (discrepancy b n A) (ENNReal.ofReal p) (T n) ≤
      ENNReal.ofReal (C * (1 + Real.log (n+2))^5)

theorem Poisson.Process.couplings_nat (p : Process P A volume) (hb : 0 < b) :
    ∃ T : ℕ → Measure (Sample b × Ω), (∀ n, ExactCoupling b P (T n)) ∧
      ∀ n k : ℕ, 0 < k → Integrable (fun w => discrepancy b n A w ^ k) (T n) ∧
      (∫ w, discrepancy b n A w ^ k ∂T n) ≤ jointBound b n k := by
  choose D Q hc using fun n => coupling_exists hb n (rangeLimit b n)
  choose R hr using fun n => (hc n).extend p
  exact ⟨fun n => (R n).map forget,fun n => (hr n).forget_law,
    fun n _ hk => (hr n).integer_bound hb p (hc n) hk⟩

/-- Proposition 5.1 for every realization of the homogeneous Poisson process. -/
theorem Poisson.Process.proposition51 (p : Process P A volume) (hb : 0 < b) :
    ∃ T, UniformCouplings b P A T := by
  obtain ⟨T,hT,ht⟩ := p.couplings_nat hb
  refine ⟨T,hT,fun r hr => ?_⟩
  let k := ⌈r⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hr)
  obtain ⟨C,hC,hc⟩ := joint_bound b k
  refine ⟨C^((k:ℝ)⁻¹),Real.rpow_nonneg hC _,fun n => ?_⟩
  letI := (hT n).1
  have hu := (ht n k hk).2.trans (hc n).2
  rw [pow_mul] at hu
  exact real_lp_of_nat (discrepancy_ae p (hT n).2.2 n) (discrepancy_nonneg _ _ _)
    hr (Nat.le_ceil r) (pow_nonneg (ell_pos n).le 5) hC (ht n k hk).1 hu

/-- The coupling statement needs no supplied Poisson space or condition
on its construction. The underlying Poisson law works for all b. -/
theorem proposition_5_1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Ω → Cloud), Process P A volume ∧
      ∀ b : ℕ, 0 < b → ∃ T, UniformCouplings b P A T := by
  obtain ⟨Γ,mΓ,Q,B,hQ,h⟩ := process_exists
  exact ⟨Γ,mΓ,Q,hQ,B,h,fun _ hb => h.proposition51 hb⟩

end
end FirstBatch.IV
