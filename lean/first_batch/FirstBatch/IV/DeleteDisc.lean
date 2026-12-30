import FirstBatch.IV.LongMoments

/-! # Global deletion of long pointers on the actual history -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot

variable {b n m : ℕ} {R : ℝ} {x : State b}

lemma placed_inside {ι : Type*} (f : ι → Arc ℕ) {a i : ι}
    (hl : (f a).lo ≤ (f i).lo) (hr : (f i).hi ≤ (f a).hi)
    (j : ι) (h : sep f a j) : sep f i j :=
  h.imp (fun h => hr.trans h) (fun h => h.trans hl)

lemma missed_long {s : Index b} (h : s ∈ slots b n \ selected n R x) :
    Long b R (target x s).val (s.1+1) := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp h
  have ht := (target x s).isLt
  exact ⟨ht,lt_of_not_ge fun h =>
    hn (mem_filter.mpr ⟨hs,mem_filter.mpr ⟨mem_range.mpr ht,h⟩⟩)⟩

lemma disc_interior (n : ℕ) (R : ℝ) (x : State b) :
    InteriorBound (sep (pointerArc (path x))) (fun s => s.1+1)
      (selected n R x) (slots b n \ selected n R x) (discWeight n R x) := by
  intro a ha
  have hm := missed_long ha
  have h₁ : a.1+1 ≤ n := (mem_slots _ _ _).mp (mem_sdiff.mp ha).1
  have h₂ : (target x a).val ≤ n := hm.1.le.trans h₁
  refine ⟨discBlock n R ((target x a).val+1) (a.1+1) x,?_,?_,?_⟩
  · intro s hs
    obtain ⟨hs,_,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,h.le⟩
  · intro s hs
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hs
    exact placed_inside _ ((Nat.le_succ _).trans hl) hr.le
  · exact le_interiorSum (g := fun i j => discG n R (i+1) j x)
      (fun _ _ => discG_nonneg _ _ _ _ _) h₂ h₁ hm

lemma past_slots (b : ℕ) (hm : m ≤ n) :
    past (fun s => s.1+1) m (slots b n) = slots b m := by
  ext ⟨i,j⟩
  simp only [past,mem_filter,mem_slots]
  omega

lemma disc_delete (R : ℝ) (x : State b) (hm : m ≤ n) :
    |L (path x) m - shortLog n R x m| ≤ discLong n R x := by
  let A := selected n R x
  let D := slots b n \ A
  have hs : A ⊆ slots b n := filter_subset _ _
  have he : A ∪ D = slots b n := union_sdiff_of_subset hs
  have h := weighted_delete (sep_symm _) (sep_irrefl _) (discWeight_nonneg n R x)
    (disc_interior n R x) disjoint_sdiff_self_right m
  have ht := past_mono (fun s : Index b => s.1+1) m hs
  have h₁ : logPacks (sep (pointerArc (path x))) (past (fun s => s.1+1) m (slots b n)) =
      L (path x) m := by
    rw [past_slots b hm,L,← interval_representation]
    rfl
  rw [he,h₁] at h
  have h₂ := logPacks_mono (sep (pointerArc (path x))) ht
  rw [h₁] at h₂
  rw [shortLog,abs_of_nonneg (sub_nonneg.mpr h₂)]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (discWeight_nonneg _ _ _)
  have hc : D.card ≤ (slots b n).card := card_le_card sdiff_subset
  rw [card_slots] at hc
  exact_mod_cast hc

end
end FirstBatch.IV.ClockGrid
