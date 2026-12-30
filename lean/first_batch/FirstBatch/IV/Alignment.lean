import FirstBatch.IV.Clock
import FirstBatch.IV.Deletion

/-! # All-prefix comparison after matching endpoint cells

Short matched items have the same labels. The condition used below is
weaker than the manuscript's no-collision rule. Only right-left ties
between distinct intervals can change their order comparison.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} {b : ℕ}

def inCell (b i : ℕ) (x : ℝ) :=
  clock b i ≤ x ∧ x < clock b (i+1)

def Aligned (b : ℕ) (d : ι → Arc ℕ) (p : ι → Arc ℝ) (S : Finset ι) : Prop :=
  (∀ i ∈ S, inCell b (d i).lo (p i).lo ∧ inCell b (d i).hi (p i).hi) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).hi ≠ (d j).lo)

lemma inCell_lt {i j : ℕ} {x y : ℝ} (hx : inCell b i x)
    (hy : inCell b j y) (hij : i < j) : x < y :=
  hx.2.trans_le ((clock_mono b (show i+1 ≤ j from hij)).trans hy.1)

lemma inCell_le_iff {i j : ℕ} {x y : ℝ} (hx : inCell b i x)
    (hy : inCell b j y) (hij : i ≠ j) : i ≤ j ↔ x ≤ y := by
  constructor
  · intro h
    exact (inCell_lt hx hy (lt_of_le_of_ne h hij)).le
  · intro h
    exact le_of_not_gt fun hj => not_le_of_gt (inCell_lt hy hx hj) h

lemma aligned_prefix {d : ι → Arc ℕ} {p : ι → Arc ℝ} {S : Finset ι}
    (ha : Aligned b d p S) (m : ℕ) :
    logPacks (sep d) (past (fun i => (d i).hi) m S) =
    logPacks (sep p) (past (fun i => (d i).hi) m S) := by
  unfold logPacks
  congr 2
  apply countPacks_congr
  intro i hi j hj hn
  have hi' := (mem_filter.mp hi).1
  have hj' := (mem_filter.mp hj).1
  exact or_congr
    (inCell_le_iff (ha.1 i hi').2 (ha.1 j hj').1 (ha.2 i hi' j hj' hn))
    (inCell_le_iff (ha.1 j hj').2 (ha.1 i hi').1 (ha.2 j hj' i hi' hn.symm))

def cellPrefix (p : ι → Arc ℝ) (b m : ℕ) (S : Finset ι) :=
  S.filter (fun i => (p i).hi < clock b (m+1))

lemma cellPrefix_eq {p : ι → Arc ℝ} {rank : ι → ℕ} {S : Finset ι}
    (h : ∀ i ∈ S, inCell b (rank i) (p i).hi) (m : ℕ) :
    cellPrefix p b m S = past rank m S := by
  ext i
  simp only [past, cellPrefix, mem_filter]
  refine and_congr_right fun hi => ⟨fun hp => ?_, fun hm => ?_⟩
  · by_contra! h'
    exact (not_le_of_gt hp) ((clock_mono b (show m+1 ≤ rank i from h')).trans (h i hi).1)
  · exact (h i hi).2.trans_le (clock_mono b (Nat.succ_le_succ hm))

variable [DecidableEq ι]

lemma prefix_loss {R : ι → ι → Prop} (sym : Symmetric R) (irr : Irreflexive R)
    {rank : ι → ℕ} {S D E : Finset ι} {h : ℕ}
    (hc : Certified R rank (S ∪ E) D h) (hd : Disjoint (S ∪ E) D) (m : ℕ) :
    |logPacks R (past rank m (S ∪ E ∪ D)) - logPacks R (past rank m S)| ≤
      D.card * (1 / (2:ℝ)^h) + E.card * Real.log 2 := by
  have hs : past rank m S ⊆ past rank m (S ∪ E ∪ D) := by
    rw [past_union, past_union]
    exact subset_union_left.trans subset_union_left
  rw [abs_of_nonneg (sub_nonneg.mpr (logPacks_mono R hs))]
  linarith [certified_delete sym irr hc hd m, past_cost sym rank m S E]

/-- Pathwise all-prefix estimate (5.33). `E₁,E₂` contain the ordinary deletions,
`D₁,D₂` the long intervals. The right side is independent of the prefix. -/
theorem all_prefix_bound {d : ι → Arc ℕ} {p : ι → Arc ℝ}
    {S E₁ E₂ D₁ D₂ : Finset ι} {rank : ι → ℕ} {h : ℕ}
    (ha : Aligned b d p S)
    (hc₁ : Certified (sep d) (fun i => (d i).hi) (S ∪ E₁) D₁ h)
    (hc₂ : Certified (sep p) rank (S ∪ E₂) D₂ h)
    (hd₁ : Disjoint (S ∪ E₁) D₁) (hd₂ : Disjoint (S ∪ E₂) D₂)
    (hcell : ∀ i ∈ S ∪ E₂ ∪ D₂, inCell b (rank i) (p i).hi)
    (hrank : ∀ i ∈ S, rank i = (d i).hi) (m : ℕ) :
    |logPacks (sep d) (past (fun i => (d i).hi) m (S ∪ E₁ ∪ D₁)) -
      logPacks (sep p) (cellPrefix p b m (S ∪ E₂ ∪ D₂))| ≤
      (D₁.card + (D₂.card:ℝ)) * (1 / (2:ℝ)^h) +
        (E₁.card + (E₂.card:ℝ)) * Real.log 2 := by
  have hs : past rank m S = past (fun i => (d i).hi) m S := by
    ext i
    simp only [past, mem_filter]
    exact and_congr_right fun hi => by rw [hrank i hi]
  have hu := prefix_loss (sep_symm d) (sep_irrefl d) hc₁ hd₁ m
  have hv := prefix_loss (sep_symm p) (sep_irrefl p) hc₂ hd₂ m
  rw [hs, abs_sub_comm] at hv
  rw [aligned_prefix ha m] at hu
  rw [cellPrefix_eq hcell]
  refine (abs_sub_le _ (logPacks (sep p) (past (fun i => (d i).hi) m S)) _).trans ?_
  linarith

end
end FirstBatch.IV
