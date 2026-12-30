import FirstBatch.IV.Match

/-! # Matching the projected and fine short intervals -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

open Grid

variable {b n N : ℕ} {R : ℝ} {φ : ℕ → ℕ} {A S : Config}

/-- Fine short boxes, excluding diagonal cells. -/
def fineShort (b n : ℕ) (R : ℝ) (φ : ℕ → ℕ) (S : Config) :=
  S.filter (fun i => coarse φ i ∈ short b n R)

def fineRank (φ : ℕ → ℕ) (e : Edge) := φ e.2

def fineLog (φ : ℕ → ℕ) (S : Config) (m : ℕ) := F (past (fineRank φ) m S)

lemma fineShort_image (b n : ℕ) (R : ℝ) (φ : ℕ → ℕ) (S : Config) :
    (fineShort b n R φ S).image (coarse φ) = S.image (coarse φ) ∩ short b n R := by
  ext e
  simp only [fineShort,mem_image,mem_filter,mem_inter]
  constructor
  · rintro ⟨i,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,hj⟩
  · rintro ⟨⟨i,hi,rfl⟩,hj⟩
    exact ⟨i,⟨hi,hj⟩,rfl⟩

lemma clean_inj {L : ℕ} (h : clean φ L S) : Set.InjOn (coarse φ) S := by
  intro i hi j hj he
  by_contra hn
  have he' : φ i.1 = φ j.1 := congrArg Prod.fst he
  exact h.2 i hi j hj ⟨hn,φ i.1,by simp [ends],by simp [ends,he']⟩

lemma clean_compatible {L : ℕ} (hφ : Monotone φ) (hs : S ⊆ window 0 N)
    (hc : clean φ L S) (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hn : i ≠ j) :
    sep arc i j ↔ compatible (coarse φ i) (coarse φ j) := by
  have he : φ i.2 ≠ φ j.1 := fun h =>
    hc.2 i hi j hj ⟨hn,φ i.2,by simp [ends],by simp [ends,h]⟩
  have he' : φ j.2 ≠ φ i.1 := fun h =>
    hc.2 j hj i hi ⟨hn.symm,φ j.2,by simp [ends],by simp [ends,h]⟩
  rw [sep_iff (mem_window.mp (hs hi)).2.1 (mem_window.mp (hs hj)).2.1,
    coarse_lt φ hφ he,coarse_lt φ hφ he']
  exact or_congr ⟨le_of_lt,fun h => lt_of_le_of_ne h he⟩
    ⟨le_of_lt,fun h => lt_of_le_of_ne h he'⟩

def fineCost (φ : ℕ → ℕ) (A : Config) := 2 * collisions (touch (ends φ)) A

lemma fineCost_nonneg (φ : ℕ → ℕ) (A : Config) : 0 ≤ fineCost φ A := by
  unfold fineCost collisions
  positivity

theorem compare_fine (hφ : Monotone φ) (ha : A ⊆ window 0 N)
    (h : ∀ i ∈ A, coarse φ i ∈ short b n R) (m : ℕ) :
    |fineLog φ A m - coarseLog (A.image (coarse φ)) m| ≤ fineCost φ A := by
  let D := damaged (touch (ends φ)) A
  let T := A \ D
  have hd : A ⊆ T ∪ D := by
    intro i hi
    by_cases h : i ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have ht : T ⊆ A := sdiff_subset
  have hc : clean φ (n+1) T :=
    ⟨fun i hi => short_subset _ _ _ (h i (ht hi)), fun _ hi _ hj => undamaged hi (ht hj)⟩
  have he : A.image (coarse φ) ⊆ T.image (coarse φ) ∪ D.image (coarse φ) := by
    rw [← image_union]
    exact image_subset_image hd
  refine (relabel_prefix (sep_symm arc) compatible_symm ht hd (image_subset_image ht) he
    (clean_inj hc) (r := fineRank φ) (t := Prod.snd) (fun _ _ => rfl)
    (clean_compatible hφ (ht.trans ha) hc) m).trans ?_
  rw [fineCost,two_mul]
  have h₁ : (D.card:ℝ) ≤ collisions (touch (ends φ)) A := damaged_le _ _
  exact add_le_add h₁ (le_trans (by exact_mod_cast (card_image_le (f := coarse φ) (s := D))) h₁)

/-- All short-interval errors on the two sides of the coupling. -/
theorem short_comparison {x : State b} (hx : valid n R x) (hφ : Monotone φ)
    (hs : S ⊆ window 0 N) {E : Config}
    (hmatch : fromSlots n R x ∪ E = (fineShort b n R φ S).image (coarse φ))
    (m : ℕ) :
    |shortLog n R x m - fineLog φ (fineShort b n R φ S) m| ≤
      error n R x + 2*(repeated n R x).card + (E.card:ℝ) +
        fineCost φ (fineShort b n R φ S) := by
  have h₁ := compare_short hx E m
  rw [hmatch] at h₁
  have h₂ := compare_fine (A := fineShort b n R φ S) (b := b) (n := n) (R := R)
    hφ ((filter_subset _ _).trans hs) (fun i hi => (mem_filter.mp hi).2) m
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (coarseLog ((fineShort b n R φ S).image (coarse φ)) m) _).trans
    (add_le_add h₁ h₂)

end
end FirstBatch.IV.Slot
