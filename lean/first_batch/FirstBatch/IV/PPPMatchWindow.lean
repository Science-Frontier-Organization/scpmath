import FirstBatch.IV.PPPMatchJoint
import FirstBatch.IV.ClockGrid

/-! # The marked coupling and its observations on a bounded window -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset
open scoped Classical NNReal ENNReal
noncomputable section

abbrev Address := Source × ℕ

def point (a : Address) (ω : Sample) : Plane := (ω a.1).2.1 a.2

def line (ω : Sample) (i : Source) : Finset Address :=
  (range (ω i).1.1).image (Prod.mk i)

def addresses (s : Finset Source) (ω : Sample) := s.biUnion (line ω)

def markedCloud (s : Finset Source) (ω : Sample) : Cloud :=
  (addresses s ω).image (fun a => point a ω)

/-- Keep the matched process inside the short region. Use the independent
background process on its complement, including beyond the horizon. -/
def cloud (b n N : ℕ) (ω : Joint) : Cloud :=
  let R := Discrepancy.cutoff n
  ((markedCloud (both b n R) ω.1).filter (fun p => p ∈ region b n R ∩ triangle N)) ∪
    ((PPP.cloud N ω.2).filter (fun p => p ∉ region b n R))

def dCount {b : ℕ} (x : FirstBatch.IV.Sample b) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  ((FirstBatch.IV.slots b n).filter (fun s => (s.1+1,(x s).val) = r)).card

def mismatch {b : ℕ} (x : FirstBatch.IV.Sample b) (S : Cloud) (n : ℕ) (R : ℝ) : ℝ :=
  ∑ r ∈ pairs b n R, |(dCount x n r:ℝ) - (countIn (box b r.1 r.2) S:ℝ)|

lemma region_horizon (b n : ℕ) (R : ℝ) :
    region b n R ⊆ triangle (ClockGrid.horizon b n) := by
  intro p hp
  obtain ⟨ha,hc,ht⟩ := region_valid hp
  exact ⟨ha,hc,ht.trans (by linarith [ClockGrid.horizon_ge b n])⟩

lemma line_disjoint (s : Finset Source) (ω : Sample) :
    (↑s : Set Source).PairwiseDisjoint (line ω) := by
  intro i _ j _ h
  refine Finset.disjoint_left.mpr fun a hi hj => ?_
  obtain ⟨_,_,rfl⟩ := mem_image.mp hi
  obtain ⟨_,_,he⟩ := mem_image.mp hj
  exact h (congrArg Prod.fst he.symm)

lemma items_addresses (s : Finset Source) (ω : Sample) (D : Set Plane) :
    items s D ω = ∑ a ∈ addresses s ω, PPP.hit D (point a ω) := by
  rw [items,addresses,sum_biUnion (line_disjoint s ω)]
  refine sum_congr rfl fun i _ => ?_
  rw [line,sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  rfl

lemma mem_cloud {p : Plane} {b n N : ℕ} {ω : Joint} :
    p ∈ cloud b n N ω ↔
      (p ∈ markedCloud (both b n (Discrepancy.cutoff n)) ω.1 ∧
        p ∈ region b n (Discrepancy.cutoff n) ∧ p ∈ triangle N) ∨
      (p ∈ PPP.cloud N ω.2 ∧ p ∉ region b n (Discrepancy.cutoff n)) := by
  simp only [cloud,mem_union,mem_filter,Set.mem_inter_iff]

end
end FirstBatch.IV.Poisson.Marked
