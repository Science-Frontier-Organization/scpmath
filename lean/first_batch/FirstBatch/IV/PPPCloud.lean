import FirstBatch.IV.PPPSampling

/-! # Consistent finite restrictions of a single random configuration

The same labeled points are used in every window. The construction can
be defined as the empty configuration on the measurable null set where
any coordinate is invalid or any two endpoints coincide. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

@[fun_prop] lemma measurable_mark (i : Index) : Measurable (mark i) :=
  (measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd

def regular (ω : Sample) := inLayers ω ∧ noTies ω

lemma regular_meas : MeasurableSet {ω | regular ω} := by
  have m₁ : MeasurableSet {ω | inLayers ω} := by
    unfold inLayers
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_mark i) (measurable_shell _)
  have m₂ : MeasurableSet {ω | noTies ω} := by
    unfold noTies
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    exact MeasurableSet.iInter fun _ =>
      ((measurable_mark i).prodMk (measurable_mark j)) separate_measurable
  exact m₁.inter m₂

lemma regular_ae (S : Source) : ∀ᵐ ω ∂sampleLaw S, regular ω :=
  (inLayers_ae S).and (noTies_ae S)

lemma mark_injective {ω : Sample} (h : regular ω) : Function.Injective (fun i => mark i ω) := by
  intro i j hij
  by_contra hne
  exact (h.2 i j hne).1 (congrArg Prod.fst hij)

def rowLabels (ω : Sample) (n : ℕ) : Finset Index := (range (ω n).1).image (Prod.mk n)
def labels (N : ℕ) (ω : Sample) : Finset Index := (range N).biUnion (rowLabels ω)
def cloud (N : ℕ) (ω : Sample) : Cloud :=
  if regular ω then (labels N ω).image (fun i => mark i ω) else ∅

lemma mem_labels {N : ℕ} {ω : Sample} {i : Index} :
    i ∈ labels N ω ↔ i.1 < N ∧ i.2 < (ω i.1).1 := by
  rcases i with ⟨n,k⟩
  simp [labels,rowLabels]

lemma labels_disjoint (N : ℕ) (ω : Sample) :
    (↑(range N) : Set ℕ).PairwiseDisjoint (rowLabels ω) := by
  intro n _ m _ hnm
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  obtain ⟨l,_,he⟩ := mem_image.mp hj
  exact hnm (congrArg Prod.fst he.symm)

lemma mem_cloud {N : ℕ} {ω : Sample} {p : Plane} :
    p ∈ cloud N ω ↔ regular ω ∧ ∃ i, (i : Index).1 < N ∧ i.2 < (ω i.1).1 ∧ mark i ω = p := by
  unfold cloud
  split
  · rename_i h
    simp only [h,true_and,mem_image,mem_labels,and_assoc]
  · rename_i h
    simp [h]

lemma cloud_valid (ω : Sample) (N : ℕ) (p : Plane) (hp : p ∈ cloud N ω) : p ∈ triangle N := by
  obtain ⟨h,i,hi,_,rfl⟩ := mem_cloud.mp hp
  exact triangle_mono hi (h.1 i).1

lemma cloud_consistent (ω : Sample) (n N : ℕ) (hn : n ≤ N) :
    cloud n ω = (cloud N ω).filter (fun p => p.2 < (n:ℝ)) := by
  ext p
  rw [mem_filter]
  constructor
  · intro hp
    refine ⟨?_,(cloud_valid ω n p hp).2.2⟩
    obtain ⟨h,i,hi,hk,he⟩ := mem_cloud.mp hp
    exact mem_cloud.mpr ⟨h,i,hi.trans_le hn,hk,he⟩
  · rintro ⟨hp,ht⟩
    obtain ⟨h,i,_,hk,rfl⟩ := mem_cloud.mp hp
    exact mem_cloud.mpr ⟨h,i,Nat.cast_lt.mp ((shell_height _ (h.1 i)).1.trans_lt ht),hk,rfl⟩

lemma cloud_separated (ω : Sample) (N : ℕ) : separated (cloud N ω) := by
  intro p hp q hq hpq
  obtain ⟨h,i,_,_,rfl⟩ := mem_cloud.mp hp
  obtain ⟨_,j,_,_,rfl⟩ := mem_cloud.mp hq
  exact h.2 i j (fun e => hpq (by rw [e]))

lemma cloud_clear (S : Source) (u : ℝ) :
    ∀ᵐ ω ∂sampleLaw S, ∀ N, clearAt (cloud N ω) u := by
  filter_upwards [clear_ae S u] with ω h
  intro N p hp
  obtain ⟨_,i,_,_,rfl⟩ := mem_cloud.mp hp
  exact h i

end
end FirstBatch.IV.Poisson.PPP
