import FirstBatch.IV.Relabel
import FirstBatch.IV.Deletion

/-! # All-prefix comparison under partial relabelling -/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {A S D : Finset ι} {B E : Finset κ} {R : ι → ι → Prop} {Q : κ → κ → Prop}
  {e : ι → κ} {r : ι → ℕ} {t : κ → ℕ}

lemma partial_loss (sym : Symmetric R) (hs : S ⊆ A) (hd : A ⊆ S ∪ D) :
    0 ≤ logPacks R A - logPacks R S ∧ logPacks R A - logPacks R S ≤ (D.card:ℝ) := by
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact ⟨sub_nonneg.mpr (logPacks_mono _ hs),
    (sub_le_sub (logPacks_mono _ hd) le_rfl).trans ((delete_cost sym S D).trans
      (mul_le_of_le_one_right (by positivity) h₂))⟩

omit [DecidableEq ι] in
lemma past_mono (r : ι → ℕ) (m : ℕ) (hs : S ⊆ A) : past r m S ⊆ past r m A :=
  filter_subset_filter _ hs

lemma partial_loss_past (sym : Symmetric R) (hs : S ⊆ A) (hd : A ⊆ S ∪ D)
    (r : ι → ℕ) (m : ℕ) :
    0 ≤ logPacks R (past r m A) - logPacks R (past r m S) ∧
    logPacks R (past r m A) - logPacks R (past r m S) ≤ (D.card:ℝ) := by
  apply partial_loss sym (past_mono r m hs)
  refine (past_mono r m hd).trans ?_
  rw [past_union]
  exact union_subset_union (Subset.refl _) (filter_subset _ _)

omit [DecidableEq ι] in
lemma past_image (h : ∀ i ∈ S, r i = t (e i)) (m : ℕ) :
    (past r m S).image e = past t m (S.image e) := by
  ext j
  simp only [past,mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,h₁⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,(h i hi) ▸ h₁⟩
  · rintro ⟨⟨i,hi,rfl⟩,h₁⟩
    exact ⟨i,⟨hi,by rw [h i hi]; exact h₁⟩,rfl⟩

theorem relabel_prefix (hr : Symmetric R) (hq : Symmetric Q)
    (hs : S ⊆ A) (hd : A ⊆ S ∪ D) (ht : S.image e ⊆ B) (he : B ⊆ S.image e ∪ E)
    (hinj : Set.InjOn e S) (hrank : ∀ i ∈ S, r i = t (e i))
    (hpres : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (R i j ↔ Q (e i) (e j))) (m : ℕ) :
    |logPacks R (past r m A) - logPacks Q (past t m B)| ≤
      (D.card:ℝ) + E.card := by
  have h₁ := partial_loss_past hr hs hd r m
  have h₂ := partial_loss_past hq ht he t m
  have hu : past r m S ⊆ S := filter_subset _ _
  have h₃ : logPacks R (past r m S) = logPacks Q (past t m (S.image e)) := by
    rw [← past_image hrank]
    unfold logPacks
    exact congrArg (fun k : ℕ => Real.log k)
      (countPacks_image (hinj.mono (coe_subset.mpr hu))
        (fun i hi j hj => hpres i (hu hi) j (hu hj)))
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,
    Nat.cast_nonneg (α := ℝ) D.card,Nat.cast_nonneg (α := ℝ) E.card]

end
end FirstBatch.IV
