import FirstBatch.IV.PPPMarkSlot

/-! # The two families on one probability space, §5.3–5.4

A left index denotes an original discrete slot. A right index denotes the
new independent Poisson batch added to one admissible rectangle. -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal
noncomputable section

abbrev Source := Index ⊕ Index
abbrev Sample := Family Source

def extra (b i j : ℕ) : Batch where
  size := (target b i j - (b:ℝ)/i).toNNReal
  locations := uniform b i j
  coin := Measure.dirac false
  fallback := Measure.dirac 0

def data (b : ℕ) (R : ℝ) : Source → Batch
  | .inl (i,_) => slot b i R
  | .inr (i,j) => extra b i j

def prob (b : ℕ) (R : ℝ) := family (data b R)
instance prob_probability (b : ℕ) (R : ℝ) : IsProbabilityMeasure (prob b R) := family_prob _

def pairs (b n : ℕ) (R : ℝ) : Finset Index :=
  (Icc 1 n).biUnion fun i => (admissible b i R).image (fun j => (i,j))

def original (b n : ℕ) : Finset Source := (Discrepancy.slots b n).map Function.Embedding.inl
def added (b n : ℕ) (R : ℝ) : Finset Source := (pairs b n R).map Function.Embedding.inr
def both (b n : ℕ) (R : ℝ) := original b n ∪ added b n R

def region (b n : ℕ) (R : ℝ) : Set Plane := ⋃ r ∈ pairs b n R, box b r.1 r.2

variable {b n i j : ℕ} {R : ℝ} {r : Index}

lemma data_inl (b : ℕ) (R : ℝ) (i : Index) :
    data b R (.inl i) = slot b i.1 R := by cases i; rfl

lemma data_inr (b : ℕ) (R : ℝ) (i : Index) :
    data b R (.inr i) = extra b i.1 i.2 := by cases i; rfl

lemma extra_size (hb : 0 < b) (hji : j < i) :
    ((extra b i j).size:ℝ) = target b i j - (b:ℝ)/i :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (match_direction hb hji).le)

lemma pair_mem : r ∈ pairs b n R ↔ r.1 ∈ Icc 1 n ∧ r.2 ∈ admissible b r.1 R := by
  rcases r with ⟨i,j⟩
  simp [pairs,eq_comm,and_assoc]

lemma pair_lt (hr : r ∈ pairs b n R) : r.2 < r.1 :=
  mem_range.mp (mem_filter.mp (pair_mem.mp hr).2).1

lemma sum_pairs {M : Type*} [AddCommMonoid M] (b n : ℕ) (R : ℝ) (f : Index → M) :
    ∑ r ∈ pairs b n R, f r = ∑ i ∈ Icc 1 n, ∑ j ∈ admissible b i R, f (i,j) := by
  have hd : (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint
      (fun i => (admissible b i R).image (fun j => (i,j))) := by
    intro i _ i' _ hi
    refine Finset.disjoint_left.mpr fun p h h' => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨j',_,he⟩ := mem_image.mp h'
    exact hi (congrArg Prod.fst he.symm)
  rw [pairs,sum_biUnion hd]
  exact sum_congr rfl fun _ _ => sum_image fun _ _ _ _ he => congrArg Prod.snd he

lemma source_disjoint (b n : ℕ) (R : ℝ) : Disjoint (original b n) (added b n R) := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨i,_,rfl⟩ := mem_map.mp h₁
  obtain ⟨j,_,he⟩ := mem_map.mp h₂
  cases he

lemma source_indep (b n : ℕ) (R : ℝ) :
    IndepFun (fun ω : Sample => fun i : original b n => ω i)
      (fun ω => fun i : added b n R => ω i) (prob b R) :=
  (family_indep (data b R)).indepFun_finset _ _ (source_disjoint b n R)
    (fun _ => measurable_pi_apply _)

lemma region_measurable (b n : ℕ) (R : ℝ) : MeasurableSet (region b n R) :=
  Finset.measurableSet_biUnion _ fun _ _ => box_measurable _ _ _

lemma box_subset_region (hr : r ∈ pairs b n R) : box b r.1 r.2 ⊆ region b n R :=
  fun _ h => Set.mem_iUnion₂.mpr ⟨r,hr,h⟩

lemma region_valid {p : Plane} (h : p ∈ region b n R) :
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < clock b (n+1) := by
  obtain ⟨r,hr,hp⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨ha,hb,hc⟩ := box_valid (pair_lt hr) hp
  exact ⟨ha,hb,hc.trans_le (clock_mono _ (Nat.succ_le_succ
    (mem_Icc.mp (pair_mem.mp hr).1).2))⟩

lemma region_sum (hb : 0 < b) (n : ℕ) (R : ℝ) {D : Set Plane} (mD : MeasurableSet D) :
    volume.real (D ∩ region b n R) =
      ∑ r ∈ pairs b n R, volume.real (D ∩ box b r.1 r.2) := by
  have hd : (↑(pairs b n R) : Set Index).PairwiseDisjoint
      (fun r => D ∩ box b r.1 r.2) :=
    fun _ _ _ _ h => (box_disjoint hb h).mono Set.inter_subset_right Set.inter_subset_right
  have he : D ∩ region b n R = ⋃ r ∈ pairs b n R, D ∩ box b r.1 r.2 := by
    simp only [region,Set.inter_iUnion]
  rw [he]
  exact measureReal_biUnion_finset hd (fun _ _ => mD.inter (box_measurable _ _ _))
    (fun _ _ => ne_top_of_le_ne_top (box_finite _ _ _) (measure_mono Set.inter_subset_right))

/-- The sample is enlarged by a literal disjoint union of sources. -/
lemma superposition (b n : ℕ) (R : ℝ) (D : Set Plane) (ω : Sample) :
    items (both b n R) D ω = items (original b n) D ω + items (added b n R) D ω :=
  sum_union (source_disjoint b n R)

end
end FirstBatch.IV.Poisson.Marked
