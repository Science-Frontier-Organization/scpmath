import FirstBatch.IV.PPPMatchSimple

/-! # From the labeled sample to the actual cloud counts -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {b n : ℕ} {R : ℝ} {ω : Sample} {D : Set Plane}

lemma count_marked (hs : simple b n R ω) (s : Finset Source) (hD : D ⊆ region b n R) :
    countIn D (markedCloud s ω) = items s D ω := by
  have hi : Set.InjOn (fun a => point a ω)
      (↑((addresses s ω).filter fun a => point a ω ∈ D) : Set Address) := by
    intro a ha c hc he
    by_contra h
    exact (hs a c h (hD (mem_filter.mp hc).2)).1 (congrArg Prod.fst he)
  rw [countIn,markedCloud,Finset.filter_image,Finset.card_image_of_injOn hi,
    Finset.card_filter,items_addresses]
  rfl

lemma count_cloud {ω : Joint} (hs : simple b n (Discrepancy.cutoff n) ω.1)
    (hD : D ⊆ region b n (Discrepancy.cutoff n)) :
    countIn D (cloud b n (ClockGrid.horizon b n) ω) =
      items (both b n (Discrepancy.cutoff n)) D ω.1 := by
  rw [← count_marked hs _ hD,countIn,countIn]
  congr 1
  ext p
  rw [mem_filter,mem_filter,mem_cloud]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨h.elim (fun h' => h'.1) (fun h' => (h'.2 (hD hp)).elim),hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨Or.inl ⟨h,hD hp,region_horizon _ _ _ (hD hp)⟩,hp⟩

def part (b : ℕ) (x : Draw) (r : ℕ × ℕ) : ℝ :=
  PPP.rowTally (box b r.1 r.2) (row x)

lemma part_nonneg (b : ℕ) (x : Draw) (r : ℕ × ℕ) : 0 ≤ part b x r := Nat.cast_nonneg _

lemma at_most_one (hb : 0 < b) (s : Finset (ℕ × ℕ)) (p : Plane) :
    ∑ r ∈ s, PPP.hit (box b r.1 r.2) p ≤ 1 := by
  by_cases h : ∃ r ∈ s, p ∈ box b r.1 r.2
  · obtain ⟨r,hr,hp⟩ := h
    rw [sum_eq_single_of_mem r hr]
    · simp [PPP.hit,hp]
    · intro j _ hne
      exact if_neg fun h' => (Set.disjoint_left.mp (box_disjoint hb hne)) h' hp
  · push_neg at h
    have he (r) (hr : r ∈ s) : PPP.hit (box b r.1 r.2) p = 0 := if_neg (h r hr)
    rw [sum_eq_zero he]
    exact zero_le_one

lemma part_sum (hb : 0 < b) (s : Finset (ℕ × ℕ)) (x : Draw) :
    ∑ r ∈ s, part b x r ≤ (x.1.1:ℝ) := by
  rw [show (∑ r ∈ s, part b x r) =
      ((∑ r ∈ s, PPP.rowTally (box b r.1 r.2) (row x) : ℕ):ℝ) by simp [part]]
  apply Nat.cast_le.mpr
  unfold PPP.rowTally
  rw [sum_comm]
  exact (sum_le_sum (fun k _ => at_most_one hb s ((row x).2 k))).trans_eq (by simp [row])

lemma items_sum (hb : 0 < b) (s : Finset (ℕ × ℕ)) (t : Finset Source) (ω : Sample) :
    ∑ r ∈ s, (items t (box b r.1 r.2) ω:ℝ) ≤ (items t Set.univ ω:ℝ) := by
  simp only [items,Nat.cast_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  refine (part_sum hb s (ω i)).trans_eq ?_
  simp [PPP.rowTally,PPP.hit,row]

theorem added_cost (hb : 0 < b) (n : ℕ) (ω : Joint) :
    ∑ r ∈ pairs b n (Discrepancy.cutoff n),
       (items (added b n (Discrepancy.cutoff n)) (box b r.1 r.2) ω.1 : ℝ) ≤ cost₂ b n ω :=
  items_sum hb _ _ _

end
end FirstBatch.IV.Poisson.Marked
