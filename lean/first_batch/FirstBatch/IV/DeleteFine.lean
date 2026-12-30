import FirstBatch.IV.DeleteDisc

/-! # Global deletion of long and diagonal grid intervals -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n m : ℕ} {R : ℝ} {S : Config}

abbrev gridData (b n : ℕ) (S : Config) := S ∩ active b n
abbrev gridKeep (b n : ℕ) (R : ℝ) (S : Config) := S ∩ kept b n R

lemma gridKeep_subset (b n : ℕ) (R : ℝ) (S : Config) :
    gridKeep b n R S ⊆ gridData b n S := inter_subset_inter (Subset.refl _) (filter_subset _ _)

lemma dropped_long (hb : 0 < b) {e : Edge}
    (h : e ∈ gridData b n S \ gridKeep b n R S) :
    Long b R (index b n e.1) (index b n e.2) ∨ R < 0 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₁,h₃⟩ := mem_inter.mp h₁
  have h₄ := (active_iff hb).mp h₃
  have h₅ : R < clock b (index b n e.2) - clock b (index b n e.1) := by
    exact lt_of_not_ge fun hh => h₂ (mem_inter.mpr ⟨h₁,mem_filter.mpr ⟨h₃,hh⟩⟩)
  rcases (code_mono b (mesh b n) h₄.1.le).eq_or_lt with he | he
  · right
    simp only [index] at h₅
    rwa [he,sub_self] at h₅
  · exact Or.inl ⟨he,h₅⟩

lemma grid_interior (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) (S : Config) :
    InteriorBound (sep arc) (fineRank (index b n)) (gridKeep b n R S)
      (gridData b n S \ gridKeep b n R S) (gridWeight b n R S) := by
  intro e he
  let i := index b n e.1
  let j := index b n e.2
  have h : Long b R i j := (dropped_long hb he).resolve_right (not_lt.mpr hR)
  have h₁ := (active_iff hb).mp (mem_inter.mp (mem_sdiff.mp he).1).2
  refine ⟨S ∩ fineBlock b n R (i+1) j,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hs,ha⟩ := mem_inter.mp ha
    obtain ⟨hk,hw⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hs,hk⟩,((fineWindow_eq hb).mp hw).2.2.le⟩
  · intro a ha
    have hw := (fineWindow_eq hb).mp (mem_inter.mp (mem_inter.mp ha).2).2
    have hl : e.1 < a.1 := (code_mono b (mesh b n)).reflect_lt hw.1
    have hr : a.2 < e.2 := (code_mono b (mesh b n)).reflect_lt hw.2.2
    apply placed_inside
    · simp only [arc]; omega
    · simp only [arc]; omega
  · exact le_interiorSum (g := fun a c => fineG b n R (a+1) c S)
      (fun _ _ => (G_pos _).le) (h.1.le.trans h₁.2) h₁.2 h

lemma active_past (hb : 0 < b) (S : Config) (hm : m ≤ n) :
    past (fineRank (index b n)) m (gridData b n S) =
      S ∩ window 0 (mark b (mesh b n) (m+1)) := by
  ext e
  simp only [past,fineRank,gridData,mem_filter,mem_inter,active_iff hb,mem_window,
    ← code_lt hb (mesh_pos b n),index]
  by_cases hs : e ∈ S
  · simp only [hs,true_and]; omega
  · simp [hs]

def observed (b n : ℕ) (S : Config) (m : ℕ) :=
  F (S ∩ window 0 (mark b (mesh b n) (m+1)))

lemma grid_delete (hb : 0 < b) (hR : 0 ≤ R) (S : Config) (hm : m ≤ n) :
    |observed b n S m - fineLog (index b n) (gridKeep b n R S) m| ≤
      gridLong b n R S := by
  have h := weighted_delete (sep_symm _) (sep_irrefl _) (gridWeight_nonneg b n R S)
    (grid_interior hb n hR S) disjoint_sdiff_self_right m
  rw [union_sdiff_of_subset (gridKeep_subset _ _ _ _),active_past hb S hm] at h
  have ht := past_mono (fineRank (index b n)) m (gridKeep_subset b n R S)
  rw [active_past hb S hm] at ht
  unfold observed fineLog F
  rw [abs_of_nonneg (sub_nonneg.mpr (logPacks_mono _ ht))]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (gridWeight_nonneg _ _ _ _)
  have h₁ : gridData b n S \ gridKeep b n R S ⊆ fineSet b n :=
    sdiff_subset.trans (inter_subset_right.trans (active_subset b n))
  have h₂ := (card_le_card h₁).trans (window_card_le _ _)
  rw [Nat.sub_zero] at h₂
  unfold gridSize
  exact_mod_cast h₂

lemma short_kept (hb : 0 < b) (n : ℕ) (R : ℝ) (S : Config) :
    shortPart b n R S ⊆ gridKeep b n R S := by
  intro e he
  obtain ⟨hs,he⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂,h₃⟩ := mem_short.mp he
  have hl : e.1 < e.2 := (code_mono b (mesh b n)).reflect_lt h₁
  exact mem_inter.mpr ⟨hs,mem_filter.mpr ⟨(active_iff hb).mpr ⟨hl,h₂⟩,h₃⟩⟩

lemma keep_cover (hb : 0 < b) (n : ℕ) (R : ℝ) (S : Config) :
    gridKeep b n R S ⊆ shortPart b n R S ∪ diagonal (index b n) (gridData b n S) := by
  intro e he
  obtain ⟨hs,hk⟩ := mem_inter.mp he
  obtain ⟨ha,hr⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := (active_iff hb).mp ha
  rcases (code_mono b (mesh b n) h₁.le).eq_or_lt with he | he
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,ha⟩,he⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,mem_short.mpr ⟨he,h₂,hr⟩⟩)

lemma fine_delete (hb : 0 < b) (hR : 0 ≤ R) (S : Config) (hm : m ≤ n) :
    |observed b n S m - fineLog (index b n) (shortPart b n R S) m| ≤
      gridLong b n R S + diagCost b n S := by
  have hp := partial_loss_past (sep_symm arc) (short_kept hb n R S)
    (keep_cover hb n R S) (fineRank (index b n)) m
  refine (abs_sub_le _ (fineLog (index b n) (gridKeep b n R S) m) _).trans ?_
  exact add_le_add (grid_delete hb hR S hm) ((abs_of_nonneg hp.1).le.trans hp.2)

end
end FirstBatch.IV.ClockGrid
