import FirstBatch.IV.Sampling
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Strong laws from a uniform moment bound

The manuscript has bounds of every fixed order. Using the eighth moment
in place of the sixth makes the dominating series the integer p-series
with p = 2. No dependence assumptions across sample sizes are required.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal Classical

namespace FirstBatch.IV
noncomputable section

lemma fourthRoot_sq {x : ℝ} (_hx : 0 ≤ x) : (fourthRoot x)^2 = Real.sqrt x := by
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

lemma fourthRoot_fourth {x : ℝ} (hx : 0 ≤ x) : (fourthRoot x)^4 = x := by
  rw [show 4 = 2*2 from rfl, pow_mul, fourthRoot_sq hx, Real.sq_sqrt hx]

lemma fourthRoot_eighth {x : ℝ} (hx : 0 ≤ x) : (fourthRoot x)^8 = x^2 := by
  rw [show 8 = 4*2 from rfl, pow_mul, fourthRoot_fourth hx]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

lemma integrable_bounded_nat {X : Ω → ℕ} (hX : Measurable X)
    {N : ℕ} (h : ∀ ω, X ω ≤ N) (f : ℕ → ℝ) :
    Integrable (fun ω => f (X ω)) P := by
  apply (integrable_const (μ := P) (∑ k ∈ range (N+1), |f k|)).mono'
    ((measurable_of_countable f).comp hX).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le (h ω)))

lemma ae_eventually_not_mem_real {s : ℕ → Set Ω} (h : Summable fun n => P.real (s n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  apply ae_eventually_not_mem
  have he := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := P) (s := s n)) h
  rw [show (∑' n, P (s n)) = ∑' n, ENNReal.ofReal (P.real (s n)) from
    tsum_congr fun n => (ofReal_measureReal (measure_ne_top P (s n))).symm, ← he]
  exact ENNReal.ofReal_ne_top

lemma raw_moment_markov {X : Ω → ℝ} {p : ℕ} {r C : ℝ}
    (hi : Integrable (fun ω => |X ω|^p) P) (hr : 0 < r)
    (hm : (∫ ω, |X ω|^p ∂P) ≤ C) :
    P.real {ω | r ≤ |X ω|} ≤ C / r^p := by
  have hu := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => |X ω|^p) (ae_of_all P fun _ => by positivity) hi (r^p)
  apply (le_div_iff₀ (by positivity : 0 < r^p)).mpr
  rw [mul_comm]
  refine le_trans ?_ (hu.trans hm)
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (fun _ h => pow_le_pow_left₀ hr.le h p)) (by positivity)

theorem eighth_ae_limit {X : ℕ → Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (fun ω => |X n ω|^8) P)
    (h : ∀ n > 0, (∫ ω, |X n ω|^8 ∂P) ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω / fourthRoot n) atTop (𝓝 0) := by
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |X n ω| < ε * fourthRoot n := by
    let s : ℕ → Set Ω := fun n => {ω | ε * fourthRoot n ≤ |X n ω|}
    have hs : Summable fun n => P.real (s n) := by
      apply (summable_nat_add_iff 1).mp
      have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
        (C / ε^8)
      refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
        ((summable_nat_add_iff 1).mpr hsum)
      intro n
      apply (raw_moment_markov (X := X (n+1)) (hi (n+1))
        (mul_pos hε (fourthRoot_pos (by positivity : 0 < ((n+1:ℕ):ℝ))))
        (h _ (Nat.succ_pos _))).trans_eq
      rw [mul_pow, fourthRoot_eighth (by positivity)]
      ring
    simpa [s] using ae_eventually_not_mem_real hs
  have hh : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      |X n ω| < (1/((k:ℝ)+1)) * fourthRoot n :=
    ae_all_iff.mpr fun _ => he _ (by positivity)
  filter_upwards [hh] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k, eventually_gt_atTop 0] with n hn hn'
  have hp := fourthRoot_pos (show (0:ℝ) < n by positivity)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp]
  exact ((div_lt_iff₀ hp).mpr hn).trans hk

variable {b : ℕ} {μ σ : ℝ}

lemma mainPath_one (U : History b) (μ σ : ℝ) (n : ℕ) :
    mainPath U μ σ n 1 = (L U n - μ*Real.sqrt n)/(σ*fourthRoot n) := by
  simp [mainPath]

lemma adder_integrable (b n : ℕ) (f : ℕ → ℝ) :
    Integrable (fun ω : Sample b => f (adder (history ω) n)) (pointerLaw b) :=
  integrable_bounded_nat (measurable_adder b n) (fun ω => adder_upper (history ω) n) f

lemma mainPath_integrable (b n : ℕ) (μ σ : ℝ) (f : ℝ → ℝ) :
    Integrable (fun ω : Sample b => f (mainPath (history ω) μ σ n 1)) (pointerLaw b) := by
  simp_rw [mainPath_one, L]
  exact adder_integrable b n
    (fun k => f ((Real.log k - μ * Real.sqrt n) / (σ * fourthRoot n)))

/-- The p=4 case of (6.11) suffices for (1.5). -/
theorem strong_law_of_eighth (b : ℕ) (hσ : 0 < σ) {C : ℝ}
    (h : ∀ n > 0, (∫ ω : Sample b, |mainPath (history ω) μ σ n 1| ^ 8 ∂pointerLaw b) ≤ C) :
    ∀ᵐ ω ∂pointerLaw b,
      Tendsto (fun n : ℕ => L (history ω) n / Real.sqrt n) atTop (𝓝 μ) := by
  have ht := eighth_ae_limit (X := fun n ω => mainPath (history ω) μ σ n 1)
    (fun n => mainPath_integrable b n μ σ (fun x => |x|^8)) h
  filter_upwards [ht] with ω hω
  have ht' := (tendsto_const_nhds (x := μ)).add ((tendsto_const_nhds (x := σ)).mul hω)
  rw [mul_zero, add_zero] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr := fourthRoot_pos hn'
  rw [mainPath_one, div_div, mul_assoc, ← sq, fourthRoot_sq hn'.le]
  field_simp
  ring

/-- The same eighth-moment bound controls the inverse on the original
uncoupled probability space, uniformly down to level zero. -/
theorem passage_ae_of_eighth (hb : 0 < b) (hσ : 0 < σ) (hμ : 0 < μ) {C : ℝ}
    (h : ∀ n > 0, (∫ ω : Sample b, |mainPath (history ω) μ σ n 1| ^ 8 ∂pointerLaw b) ≤ C) :
    ∀ᵐ ω ∂pointerLaw b,
      Tendsto (fun y => (passage (history ω) hb y : ℝ) / y^2) atTop (𝓝 (1/μ^2)) ∧
      TendstoUniformlyOn (fun y u => Real.sqrt (passage (history ω) hb (y*u)) / (y/μ))
        (fun u => u) atTop (Set.Icc 0 1) := by
  filter_upwards [strong_law_of_eighth b hσ h] with ω hl
  exact ⟨passage_strong_law _ hb hμ hl, passage_uniform_scale _ hb hμ hl⟩

end
end FirstBatch.IV
