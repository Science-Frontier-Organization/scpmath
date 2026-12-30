import FirstBatch.III.Values

/-! # Figure 1, all eight vertices for each fixed short block -/

noncomputable section
namespace FirstBatch.III.Examples
open Finset

/-- The two black vertices in Figure 1. -/
def figureCenters : Finset (Word 3) := {0, ![1,1,1]}

/-- Round a vertex to the nearer of the two antipodes. -/
def figureCenter (t : Word 3) : Word 3 :=
  if hammingDist t 0 ≤ 1 then 0 else ![1,1,1]

theorem figureCenter_spec (t : Word 3) :
    figureCenter t ∈ figureCenters ∧ Near t (figureCenter t) ∧
    (figureCenter t = t ↔ t ∈ figureCenters) := by
  have h : ∀ i j k : Bit, let v := (![i,j,k] : Word 3)
    figureCenter v ∈ figureCenters ∧ Near v (figureCenter v) ∧
    (figureCenter v = v ↔ v ∈ figureCenters) := by
    unfold figureCenter figureCenters Near
    decide
  have ht : (![t 0,t 1,t 2] : Word 3) = t := by
    funext i
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;> rfl
  exact ht ▸ h (t 0) (t 1) (t 2)

variable {d a : ℕ}

/-- The paths here are those of (10). Every vertex is pure before the flip.
After the flip the two centers remain pure and the other vertices separate once. -/
theorem figure_one_paths (L : Layout d a 3) (s : Word a) (t : Word 3) :
    r (L.control figureCenter (s,t)) (L.grid (Translation.raw a 3) 0 (s,t)) = 0 ∧
    r (L.control figureCenter (s,t)) (L.grid (Translation.raw a 3) 1 (s,t)) =
      if t ∈ figureCenters then 0 else 1 := by
  exact ⟨L.old_pure figureCenters figureCenter figureCenter_spec _,
    (L.new_cost figureCenters figureCenter figureCenter_spec _).trans
      (L.obstruction_raw figureCenters _)⟩

/-- Exactly six of the eight vertices have cost one, for each fixed short
block. This includes both dimensions of Figure 1 and every admissible layout. -/
theorem figure_one_six (L : Layout d a 3) (s : Word a) :
    (univ.filter fun t : Word 3 =>
      r (L.control figureCenter (s,t)) (L.grid (Translation.raw a 3) 1 (s,t)) = 1).card = 6 := by
  have he : (univ.filter fun t : Word 3 =>
      r (L.control figureCenter (s,t)) (L.grid (Translation.raw a 3) 1 (s,t)) = 1) =
      figureCentersᶜ := by
    ext t
    rw [mem_filter, (figure_one_paths L s t).2, mem_compl]
    by_cases h : t ∈ figureCenters <;> simp [h]
  rw [he, card_compl, card_word, show figureCenters.card = gamma 3 from antipodes.2,
    gamma_three]
  decide

/-- Specialization to the two original path dimensions displayed in Figure 1. -/
theorem figure_one_dimensions (hd : d = 6 ∨ d = 7) :
    ∃ a, ∃ L : Layout d a 3, (∀ y, L.color y = parity y) ∧
      ∀ s : Word a, (univ.filter fun t : Word 3 =>
        r (L.control figureCenter (s,t)) (L.grid (Translation.raw a 3) 1 (s,t)) = 1).card = 6 := by
  have h := original_layout (d := d) (by omega)
  rw [show d / 2 = 3 by omega] at h
  obtain ⟨a, L, hL⟩ := h
  exact ⟨a, L, hL, figure_one_six L⟩

end FirstBatch.III.Examples
