import FirstBatch.III.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Two-point testing lower bound, including randomized decisions

The exponential tangent inequality gives the two-cell log-sum bound with
fractional test probabilities. No deterministic restriction is used. -/

noncomputable section
open Finset Real MeasureTheory
namespace FirstBatch.III
variable {X : Type} [Fintype X] {m : ℕ} {L h δ : ℝ}

private theorem test_variational (p q : Law X) (g a : X → ℝ)
    (hg : ∀ x, q x * exp (g x) = p x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (u : ℝ) :
    (1 - 2 * p.mean a) * u + 1 ≤
      p.mean g + ((1 - q.mean a) * exp u + q.mean a * exp (-u)) := by
  have hu (x) (z : ℝ) : p x * (z+1) ≤ p x * g x + q x * exp z := by
    have h₀ := mul_le_mul_of_nonneg_left (add_one_le_exp (z - g x)) (p.nonneg x)
    have he : p x * exp (z-g x) = q x * exp z := by
      rw [← hg x, mul_assoc, ← exp_add]
      ring_nf
    rw [he] at h₀
    linarith
  have hn (x) :
      p x * ((1-2*a x) * u + 1) ≤
      p x * g x + q x * ((1-a x) * exp u + a x * exp (-u)) := by
    have hl := mul_le_mul_of_nonneg_left (hu x u) (sub_nonneg.mpr (ha x).2)
    have hr := mul_le_mul_of_nonneg_left (hu x (-u)) (ha x).1
    linarith only [hl,hr]
  have hs := sum_le_sum (s := univ) fun x _ => hn x
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, ← mul_assoc,
    ← sum_mul, Law.total] at hs
  unfold Law.mean
  have htwo : ∑ i, p i * 2 * a i = 2 * ∑ i, p i * a i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [htwo] at hs
  linarith

theorem test_log_lower (p q : Law X) (g a : X → ℝ)
    (hg : ∀ x, q x * exp (g x) = p x) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hδ : 0 < δ) (hd : δ ≤ 1/8) (hp : p.mean a ≤ δ) (hq : 1 - δ ≤ q.mean a) :
    (1-2*δ) * log ((1-δ)/δ) ≤ p.mean g := by
  let u := log ((1-δ)/δ)
  have hpos : 0 < (1-δ)/δ := div_pos (by linarith) hδ
  have hu : 0 ≤ u := (log_pos ((one_lt_div hδ).mpr (by linarith))).le
  have hf : (1 - q.mean a) * exp u + q.mean a * exp (-u) ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_right hq
      (sub_nonneg.mpr (exp_le_exp.mpr (show -u ≤ u by linarith)))
    have h₁ : δ * exp u = 1-δ := by
      unfold u
      rw [exp_log hpos, mul_div_cancel₀ _ hδ.ne']
    have h₂ : (1-δ) * exp (-u) = δ := by
      rw [exp_neg, ← h₁, mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
    linarith only [ht,h₁,h₂]
  have hv := test_variational p q g a hg ha u
  have hb := mul_le_mul_of_nonneg_right hp hu
  change (1-2*δ) * u ≤ _
  linarith only [hv,hb,hf]

private theorem sum_iid (p : Law Bit) (m : ℕ) (g : Bit → ℝ) :
    (p.iid m).mean (fun w => ∑ i, g (w i)) = m * p.mean g := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Law.iid_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Law.mean_add,
      Law.mean_const, ih, Nat.cast_succ]
    ring

private def half : Prob := ⟨1/2,by norm_num,by norm_num⟩

private def alternative (hh : 0 < h) (hu : h ≤ 1/8) : Prob :=
  ⟨1/2+3*h,by linarith,by linarith⟩

private def logRatio (h : ℝ) (b : Bit) := if b = 1 then -log (1+6*h) else -log (1-6*h)

private theorem ratio_bit (hh : 0 < h) (hu : h ≤ 1/8) (b : Bit) :
    bern (alternative hh hu) b * exp (logRatio h b) = bern half b := by
  have h₀ : 0 < 1-6*h := by linarith
  have h₁ : 0 < 1+6*h := by linarith
  rcases bit_cases b with rfl | rfl <;>
    simp only [logRatio, zero_ne_one, ↓reduceIte, bern_zero, bern_one, alternative, half,
      exp_neg, exp_log h₀, exp_log h₁] <;> field_simp <;> ring

private theorem ratio_iid (hh : 0 < h) (hu : h ≤ 1/8) (w : Word m) :
    (bern (alternative hh hu)).iid m w * exp (∑ i, logRatio h (w i)) =
      (bern half).iid m w := by
  rw [exp_sum, Law.iid_apply, Law.iid_apply, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => ratio_bit hh hu _

private theorem divergence (hh : 0 < h) (hu : h ≤ 1/8) (m : ℕ) :
    ((bern half).iid m).mean (fun w => ∑ i, logRatio h (w i)) =
      -(m:ℝ)/2 * log (1-36*h^2) := by
  rw [sum_iid, mean_bern]
  simp only [half, logRatio, zero_ne_one, ↓reduceIte]
  rw [show 1-36*h^2 = (1-6*h)*(1+6*h) by ring,
    log_mul (by linarith : 1-6*h ≠ 0) (by linarith : 1+6*h ≠ 0)]
  ring

private theorem error_test (hL : 0 < L) (hh : 0 < h) (hu : h ≤ 1/8) (u : Random) :
    let f := score (Loss.failure (L*h)) L 1 half.val
    let g := score (Loss.failure (L*h)) L 1 (alternative hh hu).val
    0 ≤ u.avg f ∧ u.avg f ≤ 1 ∧ 1 ≤ u.avg f + u.avg g := by
  intro f g
  have hf : Integrable f u.law := score_integrable ..
  have hg : Integrable g u.law := score_integrable ..
  refine ⟨u.avg_nonneg (score_nonneg _ _ _ _), ?_, ?_⟩
  · rw [← u.avg_const 1]
    apply u.avg_mono hf (integrable_const _)
    intro z
    unfold f score
    rw [Loss.failure_apply]
    split <;> norm_num
  · unfold Random.avg
    rw [← integral_add hf hg]
    have he : 1 = ∫ _ : ℝ, (1:ℝ) ∂u.law := by simp
    rw [he]
    apply integral_mono (integrable_const _) (hf.add hg)
    intro z
    change (1:ℝ) ≤ f z + g z
    simp only [f,g,score,Loss.failure_apply,half,alternative]
    split_ifs <;> try norm_num
    next h₀ h₁ =>
      have hu := (abs_le.mp ((mul_le_mul_left hL).mp (not_lt.mp h₀))).2
      have hv := (abs_le.mp ((mul_le_mul_left hL).mp (not_lt.mp h₁))).1
      linarith

/-- The explicit two-point logarithmic inequality at the end of section 6.2. -/
theorem bern_test (hL : 0 < L) (hh : 0 < h) (hu : h ≤ 1/8)
    (hδ : 0 < δ) (hd : δ ≤ 1/8)
    (hm : δ ∈ guarantees (bernRisk (m := m) (Loss.failure (L*h)) L)) :
    (1-2*δ)*log ((1-δ)/δ) ≤ -(m:ℝ)/2 * log (1-36*h^2) := by
  obtain ⟨A,hA⟩ := hm
  let a := fun w => (A w).avg (score (Loss.failure (L*h)) L 1 half.val)
  let b := fun w => (A w).avg (score (Loss.failure (L*h)) L 1 (alternative hh hu).val)
  let p := (bern half).iid m
  let q := (bern (alternative hh hu)).iid m
  have he (w) : 0 ≤ a w ∧ a w ≤ 1 ∧ 1 ≤ a w + b w := error_test hL hh hu _
  have hu' : q.mean b ≤ δ := hA (alternative hh hu)
  have hsum := q.mean_mono (f := fun _ => 1) (g := fun w => a w + b w) (fun w => (he w).2.2)
  rw [Law.mean_const, Law.mean_add] at hsum
  rw [← divergence hh hu]
  exact test_log_lower p q _ a (ratio_iid hh hu) (fun w => ⟨(he w).1,(he w).2.1⟩)
    hδ hd (hA half) (by linarith)

theorem empirical_necessary (hL : 0 < L) (hh : 0 < h) (hu : h ≤ 1/8)
    (hδ : 0 < δ) (hd : δ ≤ 1/8)
    (hm : δ ∈ guarantees (bernRisk (m := m) (Loss.failure (L*h)) L)) :
    log (1/δ) ≤ 216*m*h^2 := by
  have he := bern_test hL hh hu hδ hd hm
  have hp : 0 < 1-δ := by linarith
  have hr : 0 ≤ log ((1-δ)/δ) := (log_pos ((one_lt_div hδ).mpr (by linarith))).le
  have h₁ : log (1/δ) ≤ 2*log ((1-δ)/δ) := by
    have hpow : δ ≤ (1-δ)^2 := by nlinarith
    have hl := log_le_log hδ hpow
    rw [log_pow] at hl
    rw [log_div hp.ne' hδ.ne', one_div, log_inv]
    push_cast at hl
    linarith
  have h₂ : log (1/δ) ≤ 4 * ((1-2*δ) * log ((1-δ)/δ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hd hr]
  have h₃ : -log (1-36*h^2) ≤ 108*h^2 := by
    have hh' : h^2 ≤ (1/8:ℝ)^2 := pow_le_pow_left₀ hh.le hu 2
    have ht : 0 < 1-36*h^2 := by linarith
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr ht)).trans ?_
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg h),sq_nonneg h]
  linarith only [he,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m)]

end FirstBatch.III
