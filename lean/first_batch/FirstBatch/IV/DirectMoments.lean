import FirstBatch.IV.ContinuousGrowth
import FirstBatch.IV.ContinuousTransfer

/-! # The Poisson terminal moment bound in (6.10) -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
   {A : ℕ → Ω → Cloud} {b n k : ℕ} {μ v t p : ℝ}

omit [IsProbabilityMeasure P] in
lemma integral_abs_pow_of_norm {X : Ω → ℝ} {C : ℝ} (hk : 0 < k)
    (mx : AEMeasurable X P) (hC : 0 ≤ C)
    (h : eLpNorm X (k:ℝ≥0∞) P ≤ ENNReal.ofReal C) :
    Integrable (fun ω => |X ω|^k) P ∧ (∫ ω, |X ω|^k ∂P) ≤ C^k := by
  have hm : MemLp X (k:ℝ≥0∞) P := ⟨mx.aestronglyMeasurable,h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨by simpa only [Real.norm_eq_abs] using hm.integrable_norm_pow hk.ne',?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),
    ENNReal.toReal_natCast,ENNReal.ofReal_le_ofReal_iff hC] at h
  simp only [Real.norm_eq_abs,Real.rpow_natCast] at h
  have h₀ : 0 ≤ ∫ ω, |X ω|^k ∂P := integral_nonneg fun _ => by positivity
  have he := pow_le_pow_left₀ (Real.rpow_nonneg h₀ _) h k
  rwa [Real.rpow_inv_natCast_pow h₀ hk.ne'] at he

lemma norm_abs_dom {X Y : Ω → ℝ} {D : ℝ}
    (mx : AEMeasurable X P) (hp : 1 ≤ p) (hD : 0 ≤ D)
    (h : ∀ ω, |Y ω| ≤ X ω + D) :
    eLpNorm Y (ENNReal.ofReal p) P ≤
      eLpNorm X (ENNReal.ofReal p) P + ENNReal.ofReal D := by
  have hp' : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have he := eLpNorm_add_le (g := fun _ => D) mx.aestronglyMeasurable
    aestronglyMeasurable_const hp'
  have hP : P ≠ 0 := fun e => by simpa [e] using (measure_univ (μ := P))
  rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp')) hP,
    measure_univ,ENNReal.one_rpow,mul_one,Real.enorm_eq_ofReal hD] at he
  exact (eLpNorm_mono_real (fun ω => by rw [Real.norm_eq_abs]; exact h ω)).trans he

theorem Poisson.Process.direct_centered_lp (h : Process P A volume) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      eLpNorm (fun ω => |F A ω t - m P A t|) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨C,hC,hb⟩ := h.even_growth ⌈p⌉₊
  have he : p ≤ ((2*⌈p⌉₊:ℕ):ℝ) := by
    push_cast
    linarith [Nat.le_ceil p]
  refine ⟨C ^ (((2*⌈p⌉₊:ℕ):ℝ)⁻¹),Real.rpow_nonneg hC _,fun t ht => ?_⟩
  exact (real_lp_of_nat ((h.F_coord t).sub_const (m P A t)).abs
    (fun _ => abs_nonneg _) hp he (Real.sqrt_nonneg _) hC
    (pow_integrable_abs (h.front_power _ _)) (hb t ht)).2

theorem Poisson.Process.direct_drift_lp (h : Process P A volume) (r : Rates P A μ v) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      eLpNorm (fun ω => F A ω t - μ*t) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨C,hC,hb⟩ := h.direct_centered_lp hp
  refine ⟨C+129,by positivity,fun t ht => ?_⟩
  have hd := h.mean_sharp r (zero_lt_one.trans_le ht)
  have ht' : 1 ≤ Real.sqrt t :=
    (Real.le_sqrt zero_le_one (zero_le_one.trans ht)).mpr (by simpa)
  have hg (ω : Ω) : |F A ω t - μ*t| ≤ |F A ω t - m P A t| + 129 := by
    refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm,abs_of_nonneg hd.1]
    exact hd.2
  refine (norm_abs_dom ((h.F_coord t).sub_const (m P A t)).abs hp (by norm_num) hg).trans ?_
  refine (add_le_add (hb t ht) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma clock_one (hb : 0 < b) (n : ℕ) : 1 ≤ clock b (n+1) := by
  have h : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have he := clock_sq b (n+1)
  rw [Nat.cast_succ] at he
  nlinarith [clock_nonneg b (n+1),mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    (Nat.cast_nonneg n)]

theorem Poisson.Process.equation610 (h : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun ω => |F A ω (clock b (n+1)) - μ*clock b (n+1)|^(2*k)) P ∧
      (∫ ω, |F A ω (clock b (n+1)) - μ*clock b (n+1)|^(2*k) ∂P) ≤
        C * (clock b (n+1))^k := by
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,zero_le_one,fun _ => by simp⟩
  have he : 0 < 2*k := by omega
  obtain ⟨C,hC,hg⟩ := h.direct_drift_lp r (show 1 ≤ ((2*k:ℕ):ℝ) by exact_mod_cast he)
  rw [ENNReal.ofReal_natCast] at hg
  refine ⟨C^(2*k),by positivity,fun n => ?_⟩
  have hu := integral_abs_pow_of_norm he ((h.F_coord _).sub_const _)
    (by positivity) (hg _ (clock_one hb n))
  rw [mul_pow,pow_mul (Real.sqrt _),Real.sq_sqrt (clock_nonneg _ _)] at hu
  exact hu

end
end FirstBatch.IV
