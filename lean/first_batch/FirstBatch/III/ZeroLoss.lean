import FirstBatch.III.Minimax

/-! # The zero-scale boundary of (11), for an arbitrary monotone loss -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace FirstBatch.III
variable {d m : ℕ}

theorem rawBern_zero (ℓ : Loss) (A : BernRule m) (t : Prob) :
    rawBern ℓ 0 A t = ENNReal.ofReal (ℓ 0) := by
  have h (u : Random) : expectedLoss ℓ 0 t.val u = ENNReal.ofReal (ℓ 0) := by
    simp [expectedLoss]
  unfold rawBern raw
  simp_rw [h]
  rw [←sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun w _ => ((bern t).iid m).nonneg w),
    Law.total,ENNReal.ofReal_one,one_mul]

theorem theorem7_zero (hd : 1 ≤ d) (hz : Λ d = 0) (m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ A : FullRule d m, ⨆ w, rawFull c ℓ A w) = ENNReal.ofReal (ℓ 0) ∧
    (⨅ A : ParityRule d m, ⨆ w, rawParity c ℓ A w) = ENNReal.ofReal (ℓ 0) := by
  obtain ⟨hf,hp⟩ := theorem7 hd m c ℓ
  rw [hf,hp,hz]
  simp [rawBern_zero]

theorem theorem7_one (m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ A : FullRule 1 m, ⨆ w, rawFull c ℓ A w) = ENNReal.ofReal (ℓ 0) ∧
    (⨅ A : ParityRule 1 m, ⨆ w, rawParity c ℓ A w) = ENNReal.ofReal (ℓ 0) :=
  theorem7_zero le_rfl loss_zero m c ℓ

end FirstBatch.III
