import FirstBatch.IV.ClockGrid
import FirstBatch.IV.PPPDiscrepancyClock
import FirstBatch.IV.PPPWindow

/-! # IV §5.5. Continuous admissible intervals incident to a clock cell

For a subset S of the cells, retain only intervals that have exactly one
endpoint in S. Charge each retained interval only to that endpoint.
Different charged cells then have disjoint planar regions.
-/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section

abbrev Cell (n : ℕ) := Fin (n+1)

def tile (b i : ℕ) : Set ℝ := Set.Ico (clock b i) (clock b (i+1))

/-- Pairs are indexed by their two cells, in either order. -/
def link (b : ℕ) (R : ℝ) (i j : ℕ) : Set Plane :=
  if i ≠ j ∧ |clock b i - clock b j| ≤ R then
    (tile b (min i j)) ×ˢ (tile b (max i j))
  else ∅

def incident (b : ℕ) {n : ℕ} (R : ℝ) (i : Cell n) : Set Plane :=
  ⋃ j : Cell n, link b R i j

def packet (b : ℕ) {n : ℕ} (R : ℝ) (S : Finset (Cell n)) (i : Cell n) : Set Plane :=
  if i ∈ S then ⋃ j : Cell n, ⋃ _ : j ∉ S, link b R i j else ∅

variable {b n i j k : ℕ} {R x : ℝ} {p : Plane} {S : Finset (Cell n)}

lemma tile_unique (a : x ∈ tile b i) (c : x ∈ tile b j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (not_le_of_gt a.2 ((clock_mono b h).trans c.1)).elim
  · exact h
  · exact (not_le_of_gt c.2 ((clock_mono b h).trans a.1)).elim

lemma link_spec (h : p ∈ link b R i j) :
    i ≠ j ∧ |clock b i - clock b j| ≤ R ∧
      p.1 ∈ tile b (min i j) ∧ p.2 ∈ tile b (max i j) := by
  unfold link at h
  split at h
  · exact ⟨by tauto,by tauto,h⟩
  · contradiction

lemma link_symm (b : ℕ) (R : ℝ) (i j : ℕ) : link b R i j = link b R j i := by
  simp only [link,ne_comm,abs_sub_comm,min_comm,max_comm]

lemma link_cases (h : p ∈ link b R i j) :
    (i < j ∧ p.1 ∈ tile b i ∧ p.2 ∈ tile b j) ∨
    (j < i ∧ p.1 ∈ tile b j ∧ p.2 ∈ tile b i) := by
  obtain ⟨hne,_,hm⟩ := link_spec h
  rcases lt_or_gt_of_ne hne with h'|h'
  · rw [min_eq_left h'.le,max_eq_right h'.le] at hm
    exact Or.inl ⟨h',hm⟩
  · rw [min_eq_right h'.le,max_eq_left h'.le] at hm
    exact Or.inr ⟨h',hm⟩

lemma link_measurable (b : ℕ) (R : ℝ) (i j : ℕ) : MeasurableSet (link b R i j) := by
  unfold link
  split
  · exact measurableSet_Ico.prod measurableSet_Ico
  · exact MeasurableSet.empty

lemma incident_measurable (b : ℕ) (R : ℝ) (i : Cell n) :
    MeasurableSet (incident b R i) :=
  MeasurableSet.iUnion fun _ => link_measurable ..

lemma packet_measurable (b : ℕ) (R : ℝ) (S : Finset (Cell n)) (i : Cell n) :
    MeasurableSet (packet b R S i) := by
  unfold packet
  split
  · exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => link_measurable ..
  · exact MeasurableSet.empty

lemma packet_mem {i : Cell n} :
    p ∈ packet b R S i ↔ i ∈ S ∧ ∃ j : Cell n, j ∉ S ∧ p ∈ link b R i j := by
  by_cases h : i ∈ S <;> simp [packet,h]

lemma packet_subset (b : ℕ) (R : ℝ) (S : Finset (Cell n)) (i : Cell n) :
    packet b R S i ⊆ incident b R i := by
  intro p hp
  obtain ⟨_,j,_,h⟩ := packet_mem.mp hp
  exact Set.mem_iUnion.mpr ⟨j,h⟩

lemma tile_pair_triangle (a : p.1 ∈ tile b i) (c : p.2 ∈ tile b j)
    (hij : i < j) (hj : j < n+1) : p ∈ triangle (horizon b n) := by
  refine ⟨(clock_nonneg ..).trans a.1,a.2.trans_le ((clock_mono _ hij).trans c.1),?_⟩
  have h := c.2.trans_le (clock_mono b hj)
  linarith [horizon_ge b n]

lemma incident_triangle (b : ℕ) (R : ℝ) (i : Cell n) :
    incident b R i ⊆ triangle (horizon b n) := by
  intro p hp
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
  rcases link_cases hj with ⟨h,a,c⟩|⟨h,a,c⟩
  · exact tile_pair_triangle a c h j.isLt
  · exact tile_pair_triangle a c h i.isLt

lemma packet_triangle (b : ℕ) (R : ℝ) (S : Finset (Cell n)) (i : Cell n) :
    packet b R S i ⊆ triangle (horizon b n) :=
  (packet_subset ..).trans (incident_triangle ..)

lemma packet_disjoint (b : ℕ) (R : ℝ) (S : Finset (Cell n)) :
    Pairwise (fun i j => Disjoint (packet b R S i) (packet b R S j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hi,k,hk,h⟩ := packet_mem.mp hp
  obtain ⟨hj,l,hl,g⟩ := packet_mem.mp hq
  rcases link_cases h with ⟨_,a,c⟩|⟨_,a,c⟩ <;>
    rcases link_cases g with ⟨_,u,v⟩|⟨_,u,v⟩
  · exact hne (Fin.ext (tile_unique a u))
  · exact hl ((Fin.ext (tile_unique a u) : i = l) ▸ hi)
  · exact hk ((Fin.ext (tile_unique u a) : j = k) ▸ hj)
  · exact hne (Fin.ext (tile_unique c v))

end
end FirstBatch.IV.Poisson.Collision
