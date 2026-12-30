import FirstBatch.IV.BoxMatching

/-! # Exact matching of retained rectangles, uniformly in the prefix -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section

variable {ι τ κ : Type*} [DecidableEq ι] [DecidableEq τ] [DecidableEq κ]
  {A : Finset ι} {B E : Finset τ} {U : Finset κ} {f : ι → κ} {g : τ → κ}
  {Q : τ → τ → Prop} {R : ι → ι → Prop}

private lemma cover (A S : Finset ι) : A ⊆ S ∪ A \ S := by
  intro x hx
  by_cases h : x ∈ S
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)

/-- The assumption on matching depends only on labels and surviving
endpoints. No measurable choice of the individual pairing is needed. -/
theorem compare [Nonempty ι] (hr : Symmetric R) (hq : Symmetric Q)
    (ha : ∀ i ∈ A, f i ∈ U) (hb : ∀ y ∈ B, g y ∈ U)
    (hu : Set.InjOn g ↑(B \ E))
    (he : ∀ y ∈ B \ E, ∀ z ∈ B \ E, y ≠ z → ∀ i j,
      f i = g y → f j = g z → (Q y z ↔ R i j))
    (rank : κ → ℕ) (m : ℕ) :
    |logPacks R (past (rank ∘ f) m A) - logPacks Q (past (rank ∘ g) m B)| ≤
      variation f g A B U + 2*E.card := by
  let S := retained f g A B E
  have hs : S ⊆ B \ E := filter_subset _ _
  have hs' : S ⊆ B := hs.trans sdiff_subset
  have h (y) (hy : y ∈ S) : ∃ i ∈ A, f i = g y := (mem_filter.mp hy).2
  choose! e h₁ h₂ using h
  have hi : S.image e ⊆ A := image_subset_iff.mpr h₁
  have hinj : Set.InjOn e S := by
    intro y hy z hz heq
    exact hu (hs hy) (hs hz) ((h₂ _ hy).symm.trans ((congrArg f heq).trans (h₂ _ hz)))
  have hRank (y) (hy : y ∈ S) : (rank ∘ g) y = (rank ∘ f) (e y) :=
    congrArg rank (h₂ y hy).symm
  have hFit (y) (hy : y ∈ S) (z) (hz : z ∈ S) (hne : y ≠ z) :
      Q y z ↔ R (e y) (e z) :=
    he y (hs hy) z (hs hz) hne _ _ (h₂ y hy) (h₂ z hz)
  rw [abs_sub_comm]
  refine (relabel_prefix hq hr hs' (cover _ _) hi (cover _ _) hinj hRank hFit m).trans ?_
  rw [card_sdiff hs',card_sdiff hi,Nat.cast_sub (card_le_card hs'),
    Nat.cast_sub (card_le_card hi),card_image_of_injOn hinj]
  refine le_trans ?_ (retain_total ha hb E)
  change _ ≤ (A.card:ℝ) + B.card - 2*S.card
  exact le_of_eq (by ring)

end
end FirstBatch.IV.Boxes
