import FirstBatch.IV.Discount
import FirstBatch.IV.Endpoint
import FirstBatch.IV.Deletion

/-! # Coarsening endpoint cells

A monotone map on cell indices may have unequal fibers. Its induced
coarse occupancy law is computed exactly, including the removal of
diagonal cells. Outside diagonals and endpoint collisions the coding
preserves all pack counts.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable (φ : ℕ → ℕ) {N L M : ℕ} {S A : Config}

def coarse (e : Edge) : Edge := (φ e.1,φ e.2)
def ends (e : Edge) : Finset ℕ := {φ e.1,φ e.2}
def project (L : ℕ) (S : Config) := S.image (coarse φ) ∩ window 0 L
def fiber (N i : ℕ) := (range N).filter (fun j => φ j = i)
def cellWidth (N M i : ℕ) : ℝ := (fiber φ N i).card / (M:ℝ)
def cellLaw (N M : ℕ) : Chances Edge :=
  fun e => occupiedProb (cellWidth φ N M e.1 * cellWidth φ N M e.2)

lemma fiber_product (hφ : Monotone φ) {e : Edge} (he : e.1 < e.2) (N : ℕ) :
    (window 0 N).filter (fun i => coarse φ i = e) =
      fiber φ N e.1 ×ˢ fiber φ N e.2 := by
  ext i
  simp only [mem_filter,mem_window,coarse,Prod.mk.injEq,Prod.mk.eta,mem_product,
    fiber,mem_range,Prod.ext_iff]
  constructor
  · rintro ⟨⟨_,h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁.trans h₂,h₃⟩,h₂,h₄⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    have hi : φ i.1 < φ i.2 := by rwa [h₂,h₄]
    exact ⟨⟨Nat.zero_le _,hφ.reflect_lt hi,h₃⟩,h₂,h₄⟩

lemma avg_project (hφ : Monotone φ) (N L M : ℕ) (f : Config → ℝ) :
    (bits (base M) (window 0 N)).avg (fun S => f (project φ L S)) =
      (bits (cellLaw φ N M) (window 0 L)).avg f := by
  refine merge_occupied (A := window 0 N) (J := window 0 L) (e := coarse φ) (w := fun _ => 1/(M:ℝ)^2)
    (v := fun e => cellWidth φ N M e.1 * cellWidth φ N M e.2) (fun _ _ => by positivity) ?_ f
  intro e he
  rw [fiber_product φ hφ (mem_window.mp he).2.1, sum_const, nsmul_eq_mul,card_product,
    Nat.cast_mul]
  simp only [cellWidth]
  ring

lemma coarse_lt (hφ : Monotone φ) {i j : ℕ} (hne : φ i ≠ φ j) :
    i < j ↔ φ i < φ j :=
  ⟨fun h => lt_of_le_of_ne (hφ h.le) hne, fun h => hφ.reflect_lt h⟩

lemma sep_iff {i j : Edge} (hi : i.1 < i.2) (hj : j.1 < j.2) :
    sep arc i j ↔ i.2 < j.1 ∨ j.2 < i.1 := by
  simp only [sep,arc]
  omega

def clean (φ : ℕ → ℕ) (L : ℕ) (S : Config) :=
  (∀ i ∈ S, coarse φ i ∈ window 0 L) ∧
  (∀ i ∈ S, ∀ j ∈ S, ¬ touch (ends φ) i j)

theorem clean_eq (hφ : Monotone φ) (hs : S ⊆ window 0 N) (hc : clean φ L S) :
    F S = F (project φ L S) := by
  have h : S.image (coarse φ) ⊆ window 0 L := image_subset_iff.mpr hc.1
  rw [project,inter_eq_left.mpr h]
  unfold F logPacks
  congr 2
  apply countPacks_image
  · intro i hi j hj he
    by_contra hn
    refine hc.2 i hi j hj ⟨hn,φ i.1,by simp [ends],?_⟩
    have he' : φ i.1 = φ j.1 := congrArg Prod.fst he
    simp [ends,he']
  · intro i hi j hj hn
    rw [sep_iff (mem_window.mp (hs hi)).2.1 (mem_window.mp (hs hj)).2.1,
      sep_iff (mem_window.mp (hc.1 i hi)).2.1 (mem_window.mp (hc.1 j hj)).2.1]
    refine or_congr (coarse_lt φ hφ ?_) (coarse_lt φ hφ ?_)
    · intro he
      exact hc.2 i hi j hj ⟨hn,φ i.2,by simp [ends],by simp [ends,he]⟩
    · intro he
      exact hc.2 j hj i hi ⟨hn.symm,φ j.2,by simp [ends],by simp [ends,he]⟩

def diagonal (φ : ℕ → ℕ) (S : Config) := S.filter fun i => φ i.1 = φ i.2

def spoiled (φ : ℕ → ℕ) (S : Config) := diagonal φ S ∪ damaged (touch (ends φ)) S

lemma clean_remaining (hφ : Monotone φ) (hb : ∀ i < N, φ i < L)
    (hs : S ⊆ window 0 N) : clean φ L (S \ spoiled φ S) := by
  constructor
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨_,h₁,h₂⟩ := mem_window.mp (hs hi)
    have hne : φ i.1 ≠ φ i.2 := fun h =>
      hn (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    exact mem_window.mpr ⟨Nat.zero_le _,(coarse_lt φ hφ hne).mp h₁,hb _ h₂⟩
  · intro i hi j hj
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact undamaged (mem_sdiff.mpr ⟨hi,fun h => hn (mem_union_right _ h)⟩)
      (mem_sdiff.mp hj).1

lemma F_subset_loss {T D S : Config} (ht : T ⊆ S) (hd : S ⊆ T ∪ D) :
    0 ≤ F S - F T ∧ F S - F T ≤ (D.card:ℝ) := by
  refine ⟨sub_nonneg.mpr (logPacks_mono _ ht),?_⟩
  have h₁ := delete_cost (sep_symm arc) T D
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (sub_le_sub (logPacks_mono _ hd) le_rfl).trans
    (h₁.trans (mul_le_of_le_one_right (by positivity) h₂))

lemma project_loss {D : Config} (hφ : Monotone φ) (hs : S ⊆ window 0 N)
    (hc : clean φ L (S \ D)) : |F S - F (project φ L S)| ≤ (D.card:ℝ) := by
  have hu : S ⊆ S \ D ∪ D := by
    intro i hi
    by_cases h : i ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have h₁ := F_subset_loss sdiff_subset hu
  have h₂ : project φ L (S \ D) ⊆ project φ L S :=
    inter_subset_inter (image_subset_image sdiff_subset) (Subset.refl _)
  have h₃ : project φ L S ⊆ project φ L (S \ D) ∪ D.image (coarse φ) := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    have hx := image_subset_image (f := coarse φ) hu hi
    rw [image_union] at hx
    exact (mem_union.mp hx).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hj⟩))
      (fun h => mem_union_right _ h)
  have h₄ := F_subset_loss h₂ h₃
  have h₅ : ((D.image (coarse φ)).card:ℝ) ≤ D.card := by exact_mod_cast card_image_le
  rw [clean_eq φ hφ (sdiff_subset.trans hs) hc] at h₁
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₄.1,h₄.2]

end
end FirstBatch.IV.Grid
