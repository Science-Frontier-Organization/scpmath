import FirstBatch.I.FreezeCount

namespace FirstBatch.I.Freeze
open Phase6B Phase6B.Semantic Phase6B.Mix Phase6B.Eight Phase6B.Segments
open Phase6B.Windows Phase6B.Seeds Phase6B.Triangle Phase6B.Frequency Phase6B.Volume
open Phase6B.Boolean Phase6B.Explicit Phase7B
noncomputable section

open Phase6B.Ports FirstBatch.I.Flat

variable {n u p k : ℕ} {κ : ℝ} {Q : Type}

theorem freeze_count (hu : 2 ≤ u)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) (size : qs.length ≤ 2^(4*u))
    (hk : k ≤ 8*u) (weight : volume (width u) k * 2^k ≤ 2^(8*u)) :
    2^(23*u-6) * (select (domain u p) (DataBudget G k)).length ≤ (domain u p).length := by
  refine aggregate (cut:=27*u-4) (by omega) (by omega) G rel ?_
  intro a c ok B re
  exact frozen_slice hu (sense a c) (Windows.free a c ok) re qs pool size weight hk

/-- A second proof, freezing repeated coordinates and the first free
positions needed to obtain an exact multiple of C. -/
theorem by_restriction [Finite Q] (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (pos : 0 < κ) (one : κ ≤ 1)
    (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ))) (size : Nat.card Q ≤ 2^(4*units n)) :
    2^(23*units n-6) * Xκ G κ ≤ Y n := by
  obtain ⟨hu,hp,e⟩ := exact_layout hn
  obtain ⟨qs,all,len⟩ := pool Q
  obtain ⟨hk,w⟩ := entropy_records pos one entropy
    (Nat.floor_le (mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) (width (units n)))))
  rw [Xκ_eq G pos.le,Xk_eq_select hn hp e,Y_eq_domain hn hp e]
  exact freeze_count hu _ ((reliable_relabel hn hp e G).mp rel) qs all
    (len.symm ▸ size) hk w

/-- The manuscript's last comparison, at its own threshold. The
constraint 7u ≥ C+7 is equivalent to u ≥ ceil((C+7)/7). -/
theorem paper_threshold (hu : 2 ≤ u) (h : block+7 ≤ 7*u)
    (small : κ < 1/64) :
    (2:ℝ)^(1-60*(u:ℝ)) + (2:ℝ)^(6+block-(24-64*κ)*(u:ℝ)) ≤
      (2:ℝ)^(-16*(u:ℝ)) := by
  have h' : (block:ℝ)+7 ≤ 7*(u:ℝ) := by exact_mod_cast h
  have p : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  let x : ℝ := -16*u-1
  calc
    _ ≤ (2:ℝ)^x + (2:ℝ)^x := by
      apply add_le_add
      · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold x; linarith)
      · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold x
        nlinarith [mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α:=ℝ) u)]
    _ = _ := by
      rw [←two_mul,mul_comm,← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      simp [x]

#print axioms by_restriction
#print axioms paper_threshold
end
end FirstBatch.I.Freeze
