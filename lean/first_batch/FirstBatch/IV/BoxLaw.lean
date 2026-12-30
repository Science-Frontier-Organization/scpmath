import FirstBatch.IV.Bits
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Avoidance determines a finite family of occupancy indicators

The construction is exact under merging boxes. For a deterministic union
of boxes, absence probabilities multiply. This yields the coarsened law
without an approximation or an assumption of independence after merging.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι Ω Γ : Type*} [DecidableEq ι]
  {P : FiniteLaw Ω} {Q : FiniteLaw Γ} {X : Ω → Finset ι} {Y : Γ → Finset ι}
  {A : Finset ι}

def emptyBox (T S : Finset ι) : ℝ := if S ∩ T = ∅ then 1 else 0

private lemma eliminate_one (i : ι) (f : Finset ι → ℝ) (U T S : Finset ι) :
    emptyBox T S * f (S ∩ insert i U) =
      emptyBox T S * f (insert i (S ∩ U)) +
      emptyBox (insert i T) S * (f (S ∩ U) - f (insert i (S ∩ U))) := by
  by_cases hi : i ∈ S
  · have hne : S ∩ insert i T ≠ ∅ := nonempty_iff_ne_empty.mp
      ⟨i,mem_inter.mpr ⟨hi,mem_insert_self _ _⟩⟩
    simp [emptyBox,hi,hne]
  · by_cases ht : S ∩ T = ∅ <;> simp [emptyBox,hi,ht]

/-- Void probabilities on all subfamilies characterize the joint law. -/
theorem law_of_avoidance (hx : ∀ x ∈ P.atoms, X x ⊆ A) (hy : ∀ y ∈ Q.atoms, Y y ⊆ A)
    (h : ∀ T ⊆ A, P.avg (fun x => emptyBox T (X x)) = Q.avg (fun y => emptyBox T (Y y)))
    (f : Finset ι → ℝ) : P.avg (fun x => f (X x)) = Q.avg (fun y => f (Y y)) := by
  have hu (U : Finset ι) (hU : U ⊆ A) (T : Finset ι) (hT : T ⊆ A) (g : Finset ι → ℝ) :
      P.avg (fun x => emptyBox T (X x) * g (X x ∩ U)) =
      Q.avg (fun y => emptyBox T (Y y) * g (Y y ∩ U)) := by
    induction U using Finset.induction_on generalizing T g with
    | empty =>
      simp only [inter_empty, FiniteLaw.avg_mul_const, h T hT]
    | @insert i U hi ih =>
      obtain ⟨hiA,hUA⟩ := insert_subset_iff.mp hU
      simp only [eliminate_one, FiniteLaw.avg_add]
      exact congrArg₂ (· + ·)
        (ih hUA T hT (fun S => g (insert i S)))
        (ih hUA (insert i T) (insert_subset_iff.mpr ⟨hiA,hT⟩)
          (fun S => g S - g (insert i S)))
  refine Eq.trans ?_ ((hu A (by simp) ∅ (by simp) f).trans ?_)
  · exact P.avg_congr fun x hx' => by simp [emptyBox, inter_eq_left.mpr (hx x hx')]
  · exact Q.avg_congr fun y hy' => by simp [emptyBox, inter_eq_left.mpr (hy y hy')]

def occupiedProb (t : ℝ) : Set.Icc (0:ℝ) 1 :=
  ⟨1 - Real.exp (-max t 0), sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_max_right _ _))), sub_le_self _ (Real.exp_pos _).le⟩

lemma occupiedProb_eq {t : ℝ} (ht : 0 ≤ t) :
    (occupiedProb t:ℝ) = 1 - Real.exp (-t) := by
  simp [occupiedProb,max_eq_left ht]

lemma occupiedProb_le {t : ℝ} (ht : 0 ≤ t) : (occupiedProb t:ℝ) ≤ t := by
  rw [occupiedProb_eq ht]
  linarith [Real.add_one_le_exp (-t)]

lemma occupiedProb_pos {t : ℝ} (ht : 0 < t) : 0 < (occupiedProb t:ℝ) := by
  rw [occupiedProb_eq ht.le]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

lemma occupiedProb_mono : Monotone fun t => (occupiedProb t:ℝ) := by
  intro x y h
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (max_le_max h le_rfl))) _

lemma avg_emptyBox (p : Chances ι) {T : Finset ι} (hT : T ⊆ A) :
    (bits p A).avg (fun S => emptyBox T S) = ∏ i ∈ T, (1-(p i:ℝ)) :=
  avg_absence p hT

lemma avg_emptyBox_exp {T : Finset ι} (hT : T ⊆ A)
    {w : ι → ℝ} (hw : ∀ i ∈ T, 0 ≤ w i) :
    (bits (occupiedProb ∘ w) A).avg (fun S => emptyBox T S) =
      Real.exp (-∑ i ∈ T, w i) := by
  rw [avg_emptyBox _ hT, ← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro i hi
  simp [occupiedProb_eq (hw i hi)]

variable {κ : Type*} [DecidableEq κ]

/-- Arbitrary disjoint boxes of independent elementary sites can be merged.
This is the occupancy marginal of a Poisson model of the specified areas. -/
theorem merge_occupied {J : Finset κ} {e : ι → κ} {w : ι → ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i)
    {v : κ → ℝ} (hv : ∀ j ∈ J, v j = ∑ i ∈ A.filter (fun i => e i = j), w i)
    (f : Finset κ → ℝ) :
    (bits (occupiedProb ∘ w) A).avg (fun S => f (S.image e ∩ J)) =
    (bits (occupiedProb ∘ v) J).avg f := by
  apply law_of_avoidance (X := fun S : Finset ι => S.image e ∩ J)
    (Y := id) (A := J) (fun _ _ => inter_subset_right)
    (fun _ hS => (bits_atoms _).mp hS)
  intro T hT
  let U := A.filter (fun i => e i ∈ T)
  have hu : U ⊆ A := filter_subset _ _
  have he : ∀ S ⊆ A, emptyBox T (S.image e ∩ J) = emptyBox U S := by
    intro S hS
    have he' : (S.image e ∩ J) ∩ T = ∅ ↔ S ∩ U = ∅ := by
      rw [← disjoint_iff_inter_eq_empty, ← disjoint_iff_inter_eq_empty,
        disjoint_left, disjoint_left]
      constructor
      · intro h i hi hu'
        have hi' := (mem_filter.mp hu').2
        exact h (mem_inter.mpr ⟨mem_image_of_mem _ hi,hT hi'⟩) hi'
      · intro h j hj ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hj).1
        exact h hi (mem_filter.mpr ⟨hS hi,ht⟩)
    simp only [emptyBox,he']
  have hv₀ (j) (hj : j ∈ T) : 0 ≤ v j := by
    rw [hv j (hT hj)]
    exact sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  have hsum : ∑ i ∈ U, w i = ∑ j ∈ T, v j := by
    calc
      _ = ∑ i ∈ A, if e i ∈ T then w i else 0 := sum_filter _ _
      _ = ∑ i ∈ A, ∑ j ∈ T, if e i = j then w i else 0 := by
        apply sum_congr rfl
        intro i _
        simp [eq_comm]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun j hj => (sum_filter _ _).symm.trans (hv j (hT hj)).symm
  refine Eq.trans ((bits (occupiedProb ∘ w) A).avg_congr
    (Y := fun S => emptyBox U S) (fun S hS => he S ((bits_atoms _).mp hS))) ?_
  rw [avg_emptyBox_exp hu (fun i hi => hw i (hu hi)),hsum]
  exact (avg_emptyBox_exp hT hv₀).symm

end
end FirstBatch.IV
