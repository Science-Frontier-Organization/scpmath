import FirstBatch.III.Reduction
import FirstBatch.III.Binomial

/-! # Squared error, including arbitrary randomization and no samples -/

noncomputable section
open MeasureTheory
namespace FirstBatch.III
variable {m d : ℕ}

theorem square_score {L : ℝ} (hL : 0 ≤ L) (v x : ℝ) :
    score Loss.square L 1 v x = L^2 * (intervalClip 0 1 x - v)^2 := by
  rw [score, Loss.square_apply (mul_nonneg hL (abs_nonneg _)), mul_pow, sq_abs]

def binomialRule (m : ℕ) : BernRule m := fun w => Random.point (shrink w)

theorem binomial_risk {L : ℝ} (hL : 0 ≤ L) (t : Prob) (m : ℕ) :
    bernRisk Loss.square L (binomialRule m) t ≤ L^2 / (4 * (1+Real.sqrt m)^2) := by
  unfold bernRisk binomialRule
  simp only [Random.avg_point, square_score hL, clip_eq (shrink_mem _), Law.mean_mul]
  by_cases hm : m = 0
  · subst m
    rw [Law.iid_zero]
    have h : (1/2 - t.val)^2 ≤ (1:ℝ)/4 := by nlinarith [t.2.1,t.2.2]
    simpa [shrink, div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (sq_nonneg L)
  · rw [shrink_risk t hm]
    exact le_of_eq (by ring)

private def displacement (u : Random) (s : ℝ) := u.avg (fun z => intervalClip 0 1 z - s)

private theorem square_support {L : ℝ} (hL : 0 ≤ L) (u : Random) (s t : ℝ) :
    L^2 * ((s-t)^2 + 2*((s-t) * displacement u s)) ≤ u.avg (score Loss.square L 1 t) := by
  let g := fun z => intervalClip 0 1 z - s
  have hg : Integrable g u.law := by
    apply u.bounded ((continuous_clip 0 1).sub continuous_const).measurable (1 + |s|)
    intro z
    have hv := clip_mem (show (0:ℝ) ≤ 1 by norm_num) z
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg hv.1).trans_le hv.2) le_rfl)
  let f := fun z => L^2 * ((s-t)^2 + 2*((s-t) * g z))
  have hf : Integrable f u.law :=
    ((integrable_const _).add ((hg.const_mul (s-t)).const_mul 2)).const_mul (L^2)
  have he : u.avg f = L^2 * ((s-t)^2 + 2*((s-t)*displacement u s)) := by
    unfold Random.avg f displacement
    rw [integral_const_mul, integral_add (integrable_const _) ((hg.const_mul (s-t)).const_mul 2),
      integral_const_mul, integral_const_mul]
    simp [Random.avg, g]
  rw [← he]
  refine u.avg_mono hf (score_integrable ..) fun z => ?_
  rw [square_score hL]
  unfold f g
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
  nlinarith [sq_nonneg (intervalClip 0 1 z - s)]

private theorem least_favorable_point (e : Word m → ℝ) :
    ∃ t : Prob, ((bern t).iid m).mean (fun w => (shrink w - t.val)^2) =
        1 / (4 * (1+Real.sqrt m)^2) ∧
      0 ≤ ((bern t).iid m).mean (fun w => (shrink w - t.val) * e w) := by
  by_cases hm : m = 0
  · subst m
    rcases le_total 0 (e Fin.elim0) with h | h
    · refine ⟨0,?_,?_⟩ <;> rw [Law.iid_zero] <;> norm_num [shrink]
      linarith
    · refine ⟨1,?_,?_⟩ <;> rw [Law.iid_zero] <;> norm_num [shrink]
      linarith
  obtain ⟨t,ht⟩ := zero_cross_term e
  exact ⟨t,shrink_risk t hm,ht.ge⟩

/-- A worst parameter exists even for an arbitrary Borel randomized competitor. -/
theorem bern_square_lower {L : ℝ} (hL : 0 ≤ L) (A : BernRule m) :
    ∃ t, L^2 / (4 * (1+Real.sqrt m)^2) ≤ bernRisk Loss.square L A t := by
  let e := fun w => displacement (A w) (shrink w)
  obtain ⟨t,ht,he⟩ := least_favorable_point e
  refine ⟨t, ?_⟩
  let p := (bern t).iid m
  let f := fun w : Word m => (shrink w - t.val)^2
  let g := fun w => (shrink w - t.val)*e w
  calc
    _ = L^2 * p.mean f := by unfold f p; rw [ht]; ring
    _ ≤ L^2 * (p.mean f + 2*p.mean g) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) he)) (sq_nonneg L)
    _ = p.mean (fun w => L^2 * (f w + 2 * g w)) := by
      rw [Law.mean_mul, Law.mean_add, Law.mean_mul]
    _ ≤ _ := p.mean_mono fun w => square_support hL (A w) (shrink w) t.val

theorem bern_square_minimax {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    IsLeast (guarantees (bernRisk (m := m) Loss.square L))
      (L^2 / (4 * (1+Real.sqrt m)^2)) := by
  refine ⟨⟨binomialRule m, fun t => binomial_risk hL t m⟩, ?_⟩
  rintro r ⟨A,hA⟩
  obtain ⟨t,ht⟩ := bern_square_lower hL A
  exact ht.trans (hA t)

/-- Theorem 7, exact squared minimax risk for both sampling schemes. -/
theorem theorem7_square (hd : 1 ≤ d) (m : ℕ) (c : Cost) :
    minimax (fullRisk (d := d) (m := m) c Loss.square) =
      Λ d ^ 2 / (4 * (1+Real.sqrt m)^2) ∧
    minimax (parityRisk (d := d) (m := m) c Loss.square) =
      Λ d ^ 2 / (4 * (1+Real.sqrt m)^2) := by
  obtain ⟨hf,hp⟩ := theorem7_reduction hd m c Loss.square
  have he : minimax (bernRisk (m := m) Loss.square (Λ d)) = _ :=
    (bern_square_minimax (loss_nonneg (d/2)) m).csInf_eq
  exact ⟨hf.trans he,hp.trans he⟩

end FirstBatch.III
