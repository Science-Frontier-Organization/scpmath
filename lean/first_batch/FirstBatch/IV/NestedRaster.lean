import FirstBatch.IV.RasterAverage
import FirstBatch.IV.Refinement

/-! # Simultaneous comparison on all prefixes under an integer refinement -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M N L q : ℕ} {S T : Config}

lemma restrict_project (hq : 0 < q) (hL : L ≤ N) (S : Config) :
    project (group q) L (S ∩ window 0 (L*q)) =
      project (group q) N S ∩ window 0 L := by
  ext i
  constructor
  · intro hi
    obtain ⟨he,hg⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨image_subset_image inter_subset_left he,
      window_mono le_rfl hL hg⟩,hg⟩
  · intro hi
    obtain ⟨he,hg⟩ := mem_inter.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp he).1
    obtain ⟨_,h₁,h₂⟩ := mem_window.mp hg
    have hv : p ∈ window 0 (L*q) := mem_window.mpr
      ⟨Nat.zero_le _,(group_mono q).reflect_lt h₁,(Nat.div_lt_iff_lt_mul hq).mp h₂⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,hv⟩,rfl⟩,hg⟩

lemma spoiled_mono (φ : ℕ → ℕ) (h : T ⊆ S) : spoiled φ T ⊆ spoiled φ S := by
  intro e he
  rcases mem_union.mp he with he|he
  · exact mem_union_left _ (filter_subset_filter _ h he)
  · obtain ⟨hi,j,hj,he⟩ := mem_damaged.mp he
    exact mem_union_right _ (mem_damaged.mpr ⟨h hi,j,h hj,he⟩)

def mismatch (q : ℕ) (S : Config) :=
  ((diagonal (group q) S).card:ℝ) + collisions (touch (ends (group q))) S

lemma mismatch_nonneg (q : ℕ) (S : Config) : 0 ≤ mismatch q S :=
  add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma spoiled_bound (q : ℕ) (S : Config) :
    ((spoiled (group q) S).card:ℝ) ≤ mismatch q S := by
  refine le_trans ?_ (add_le_add le_rfl (damaged_le _ _))
  unfold spoiled
  exact_mod_cast card_union_le _ _

theorem project_prefix (hq : 0 < q) (hL : L ≤ N) (S : Config) :
    |F (S ∩ window 0 (L*q)) - F (project (group q) N S ∩ window 0 L)| ≤
      mismatch q S := by
  let T := S ∩ window 0 (L*q)
  have hT : T ⊆ window 0 (L*q) := inter_subset_right
  have hu : ∀ i < L*q, group q i < L := fun _ hi => (Nat.div_lt_iff_lt_mul hq).mpr hi
  rw [← restrict_project hq hL]
  refine (project_loss _ (group_mono q) hT (clean_remaining _ (group_mono q) hu hT)).trans ?_
  exact (Nat.cast_le.mpr (card_le_card (spoiled_mono _ inter_subset_left))).trans (spoiled_bound _ _)

end
end FirstBatch.IV.Grid

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

variable {M N q : ℕ}

lemma floor_compose (hq : 0 < q) (M : ℕ) (x : ℝ) :
    group q (atCell (M*q) x) = atCell M x := by
  rw [group,atCell,← Nat.floor_div_natCast,Nat.cast_mul,mul_right_comm _ (q:ℝ),
    mul_div_cancel_right₀ _ (by positivity)]
  rfl

lemma pixel_compose (hq : 0 < q) (M : ℕ) (p : Plane) :
    coarse (group q) (pixel (M*q) p) = pixel M p :=
  Prod.ext (floor_compose hq _ _) (floor_compose hq _ _)

theorem raster_refines (hq : 0 < q) (M N : ℕ) (S : Cloud) :
    project (group q) (N*M) (raster (M*q) N S) = raster M N S := by
  ext i
  constructor
  · intro hi
    obtain ⟨he,hg⟩ := mem_inter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp hj).1
    exact mem_inter.mpr ⟨mem_image.mpr ⟨p,hp,(pixel_compose hq _ _).symm⟩,hg⟩
  · intro hi
    obtain ⟨he,hg⟩ := mem_inter.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have hw := hg
    rw [← pixel_compose hq] at hw
    obtain ⟨_,h₁,h₂⟩ := mem_window.mp hw
    have hv : pixel (M*q) p ∈ Grid.window 0 (N*(M*q)) :=
      mem_window.mpr ⟨Nat.zero_le _,(group_mono q).reflect_lt h₁,by
        rw [← mul_assoc]
        exact (Nat.div_lt_iff_lt_mul hq).mp h₂⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ hp,hv⟩,
      pixel_compose hq _ _⟩,hg⟩

end
end FirstBatch.IV.Poisson
