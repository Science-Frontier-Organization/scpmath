import FirstBatch.IV.PrefixComparison
import FirstBatch.IV.RawCollision

/-! # Short pointers versus merged short boxes, simultaneously for all prefixes -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

variable {b n : ℕ} {R : ℝ} {x : State b} {s : Index b}

def compatible (i j : Grid.Edge) := i.2 ≤ j.1 ∨ j.2 ≤ i.1

lemma compatible_symm : Symmetric compatible := fun _ _ h => Or.symm h

def selected (n : ℕ) (R : ℝ) (x : State b) :=
  (slots b n).filter fun s => (target x s).val ∈ targets R s

def assigned (x : State b) (s : Index b) : Label b := (s,pick (x s))
def edge (x : State b) (s : Index b) := key (assigned x s)
def missed (n : ℕ) (R : ℝ) (x : State b) :=
  (slots b n).filter fun s => (x s).1.card ≠ 1 ∧ pick (x s) ∈ targets R s
def matched (n : ℕ) (R : ℝ) (x : State b) :=
  (selected n R x).filter fun s => assigned x s ∈ raw n R x \ repeated n R x

lemma missed_le (n : ℕ) (R : ℝ) (x : State b) :
    ((missed n R x).card:ℝ) ≤ error n R x := by
  rw [missed,← sum_boole]
  exact sum_le_sum fun s _ => le_add_of_nonneg_right (crowd_nonneg _)

lemma selected_cover (h : valid n R x) :
    selected n R x ⊆ matched n R x ∪ (missed n R x ∪ (repeated n R x).image Prod.fst) := by
  intro s hs
  obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
  rw [h.target_eq hs₁] at hs₂
  by_cases hc : (x s).1.card = 1
  · by_cases hr : assigned x s ∈ repeated n R x
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem Prod.fst hr))
    · have ha : assigned x s ∈ raw n R x :=
        h.mem_raw.mpr ⟨hs₁,by rw [pick_single hc]; exact mem_singleton_self _⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hs,mem_sdiff.mpr ⟨ha,hr⟩⟩)
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs₁,hc,hs₂⟩))

lemma from_remaining (h : valid n R x) {a : Label b}
    (ha : a ∈ raw n R x \ repeated n R x) :
    a.1 ∈ matched n R x ∧ assigned x a.1 = a := by
  obtain ⟨hs,hj⟩ := h.mem_raw.mp (mem_sdiff.mp ha).1
  have he : (x a.1).1 = {a.2} := by
    ext j
    rw [mem_singleton]
    refine ⟨fun h' => ?_,fun h' => h'.symm ▸ hj⟩
    by_contra hn
    exact (mem_sdiff.mp ha).2 (same_row_repeat (mem_sdiff.mp ha).1
      (h.mem_raw.mpr ⟨hs,h'⟩) rfl (fun he => hn (congrArg Prod.snd he.symm)))
  have hc : (x a.1).1.card = 1 := by rw [he,card_singleton]
  have he' : pick (x a.1) = a.2 := singleton_inj.mp ((pick_single hc).symm.trans he)
  have he'' : assigned x a.1 = a := Prod.ext rfl he'
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs,?_⟩,by rwa [he'']⟩,he''⟩
  rw [h.target_eq hs,he']
  exact h.boxes hs hj

lemma match_inj (n : ℕ) (R : ℝ) (x : State b) :
    Set.InjOn (edge x) (matched n R x) := by
  intro s hs t ht he
  by_contra hn
  have h₁ := mem_sdiff.mp (mem_filter.mp hs).2
  have h₂ := mem_sdiff.mp (mem_filter.mp ht).2
  have he' : s.1+1 = t.1+1 := congrArg Prod.snd he
  exact h₁.2 (same_row_repeat h₁.1 h₂.1 (Nat.succ.inj he')
    (fun he => hn (congrArg Prod.fst he)))

lemma match_edge (h : valid n R x) (hs : s ∈ matched n R x) :
    (pointerArc (path x) s).lo = (edge x s).1 ∧
    (pointerArc (path x) s).hi = (edge x s).2 :=
  ⟨h.target_eq (mem_filter.mp (mem_filter.mp hs).1).1,rfl⟩

def shortLog (n : ℕ) (R : ℝ) (x : State b) (m : ℕ) :=
  logPacks (sep (pointerArc (path x)))
    (past (fun s => s.1+1) m (selected n R x))

def coarseLog (S : Grid.Config) (m : ℕ) :=
  logPacks compatible (past Prod.snd m S)

set_option maxHeartbeats 700000 in
theorem compare_short (h : valid n R x) (E : Grid.Config) (m : ℕ) :
    |shortLog n R x m - coarseLog (fromSlots n R x ∪ E) m| ≤
      error n R x + 2*(repeated n R x).card + (E.card:ℝ) := by
  let D := repeated n R x
  let A := matched n R x
  have hs : A ⊆ selected n R x := filter_subset _ _
  have ht : A.image (edge x) ⊆ fromSlots n R x ∪ E := by
    refine image_subset_iff.mpr fun i hi => mem_union_left _ ?_
    exact mem_image_of_mem key (mem_sdiff.mp (mem_filter.mp hi).2).1
  have he : fromSlots n R x ∪ E ⊆ A.image (edge x) ∪ (D.image key ∪ E) := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      by_cases ha' : a ∈ D
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha'))
      · obtain ⟨hj,hj'⟩ := from_remaining h (mem_sdiff.mpr ⟨ha,ha'⟩)
        exact mem_union_left _ (mem_image.mpr ⟨a.1,hj,congrArg key hj'⟩)
    · exact mem_union_right _ (mem_union_right _ he)
  have hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      (sep (pointerArc (path x)) i j ↔ compatible (edge x i) (edge x j)) := by
    intro i hi j hj _
    unfold sep compatible
    rw [(match_edge h hi).1,(match_edge h hi).2,(match_edge h hj).1,(match_edge h hj).2]
  refine (relabel_prefix (A := selected n R x) (S := A) (e := edge x)
    (B := fromSlots n R x ∪ E) (D := missed n R x ∪ D.image Prod.fst) (E := D.image key ∪ E)
    (sep_symm (pointerArc (path x))) compatible_symm hs
    (selected_cover h) ht he (match_inj n R x) (r := fun s => s.1+1) (t := Prod.snd)
      (fun _ _ => rfl) hp m).trans ?_
  have h₁ : ((missed n R x ∪ D.image Prod.fst).card:ℝ) ≤ (missed n R x).card + (D.card:ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h₂ : ((D.image key ∪ E).card:ℝ) ≤ (D.card:ℝ) + E.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  change _ ≤ error n R x + 2*D.card + (E.card:ℝ)
  linarith [missed_le n R x]

end
end FirstBatch.IV.Slot
