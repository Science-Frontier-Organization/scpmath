import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Counting labelled disjoint interval collections

All counts here are actual powerset counts. Labels are retained when endpoints
coincide. We first work with a symmetric, irreflexive compatibility relation.
This also isolates the combinatorics needed in the coupling.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV

noncomputable section

variable {ι : Type*}

/-- A collection is admissible exactly when each two distinct labels are compatible. -/
def packs (R : ι → ι → Prop) (A : Finset ι) : Finset (Finset ι) :=
  A.powerset.filter fun S => (S : Set ι).Pairwise R

def countPacks (R : ι → ι → Prop) (A : Finset ι) : ℕ := (packs R A).card

def logPacks (R : ι → ι → Prop) (A : Finset ι) : ℝ :=
  Real.log (countPacks R A)

variable {R Q : ι → ι → Prop} {A B C : Finset ι} {a : ι}

@[simp] lemma mem_packs {S : Finset ι} :
    S ∈ packs R A ↔ S ⊆ A ∧ (S : Set ι).Pairwise R := by
  simp [packs]

@[simp] lemma countPacks_empty (R : ι → ι → Prop) : countPacks R ∅ = 1 := by
  simp [countPacks, packs, filter_singleton]

lemma countPacks_pos (R : ι → ι → Prop) (A : Finset ι) : 0 < countPacks R A := by
  apply card_pos.mpr
  exact ⟨∅, mem_packs.mpr ⟨empty_subset _, by simp⟩⟩

lemma countPacks_mono (R : ι → ι → Prop) (h : A ⊆ B) :
    countPacks R A ≤ countPacks R B := by
  apply card_le_card
  intro S hS
  obtain ⟨h₁, h₂⟩ := mem_packs.mp hS
  exact mem_packs.mpr ⟨h₁.trans h, h₂⟩

lemma countPacks_congr (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (R i j ↔ Q i j)) :
    countPacks R A = countPacks Q A := by
  suffices packs R A = packs Q A by rw [countPacks, countPacks, this]
  ext S
  rw [mem_packs, mem_packs]
  exact and_congr_right fun hS =>
    ⟨fun H i hi j hj hn => (h i (hS hi) j (hS hj) hn).mp (H hi hj hn),
     fun H i hi j hj hn => (h i (hS hi) j (hS hj) hn).mpr (H hi hj hn)⟩

lemma countPacks_le_pow (R : ι → ι → Prop) (A : Finset ι) :
    countPacks R A ≤ 2 ^ A.card := by
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

lemma countPacks_pairwise (h : (A : Set ι).Pairwise R) :
    countPacks R A = 2 ^ A.card := by
  unfold countPacks packs
  rw [filter_true_of_mem, card_powerset]
  intro S hS
  exact h.mono (by simpa using mem_powerset.mp hS)

lemma logPacks_nonneg (R : ι → ι → Prop) (A : Finset ι) : 0 ≤ logPacks R A :=
  Real.log_nonneg (by exact_mod_cast countPacks_pos R A)

lemma logPacks_mono (R : ι → ι → Prop) (h : A ⊆ B) :
    logPacks R A ≤ logPacks R B :=
  Real.log_le_log (by exact_mod_cast countPacks_pos R A)
    (by exact_mod_cast countPacks_mono R h)

lemma logPacks_le (R : ι → ι → Prop) (A : Finset ι) :
    logPacks R A ≤ A.card * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast countPacks_pos R A)
    (by exact_mod_cast countPacks_le_pow R A)

variable [DecidableEq ι]

/-- Exact multiplication for two disjoint subfamilies with no conflict between them. -/
lemma countPacks_union (sym : Symmetric R) (hd : Disjoint A B)
    (hc : ∀ i ∈ A, ∀ j ∈ B, R i j) :
    countPacks R (A ∪ B) = countPacks R A * countPacks R B := by
  unfold countPacks
  rw [← card_product]
  refine card_bij (fun S _ => (S ∩ A, S ∩ B)) ?_ ?_ ?_
  · intro S hS
    have hs := (mem_packs.mp hS).2
    simp only [mem_product, mem_packs]
    exact ⟨⟨inter_subset_right, hs.mono (by simp)⟩,
           ⟨inter_subset_right, hs.mono (by simp)⟩⟩
  · intro S hS T hT h
    have h₁ := (mem_packs.mp hS).1
    have h₂ := (mem_packs.mp hT).1
    have h₃ : S ∩ A = T ∩ A := congrArg Prod.fst h
    have h₄ : S ∩ B = T ∩ B := congrArg Prod.snd h
    calc
      S = S ∩ (A ∪ B) := (inter_eq_left.mpr h₁).symm
      _ = T ∩ (A ∪ B) := by rw [inter_union_distrib_left, h₃, h₄, inter_union_distrib_left]
      _ = T := inter_eq_left.mpr h₂
  · rintro ⟨S,T⟩ h
    obtain ⟨hS, hT⟩ := mem_product.mp h
    obtain ⟨h₁, h₂⟩ := mem_packs.mp hS
    obtain ⟨h₃, h₄⟩ := mem_packs.mp hT
    refine ⟨S ∪ T, mem_packs.mpr ⟨union_subset_union h₁ h₃, ?_⟩, ?_⟩
    · intro i hi j hj hne
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact h₂ hi hj hne
      · exact hc i (h₁ hi) j (h₃ hj)
      · exact sym (hc j (h₁ hj) i (h₃ hi))
      · exact h₄ hi hj hne
    · apply Prod.ext
      · change (S ∪ T) ∩ A = S
        rw [union_inter_distrib_right, inter_eq_left.mpr h₁,
          disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h₃), union_empty]
      · change (S ∪ T) ∩ B = T
        rw [union_inter_distrib_right, inter_eq_left.mpr h₃,
          disjoint_iff_inter_eq_empty.mp (hd.mono_left h₁), empty_union]

/-- Exact deletion recurrence. After selecting a label, retain precisely
the labels compatible with it. -/
lemma countPacks_insert (sym : Symmetric R) (ha : a ∉ A) :
    countPacks R (insert a A) = countPacks R A + countPacks R (A.filter (R a)) := by
  have hno : (packs R (insert a A)).filter (fun S => a ∉ S) = packs R A := by
    ext S
    simp only [mem_filter, mem_packs]
    constructor
    · rintro ⟨⟨h₁,h₂⟩, h₃⟩
      exact ⟨fun i hi => (mem_insert.mp (h₁ hi)).resolve_left
        (fun e => h₃ (e ▸ hi)), h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨h₁.trans (subset_insert _ _), h₂⟩, fun h => ha (h₁ h)⟩
  have hyes : ((packs R (insert a A)).filter (fun S => a ∈ S)).card =
      countPacks R (A.filter (R a)) := by
    symm
    refine card_bij (fun S _ => insert a S) ?_ ?_ ?_
    · intro S hS
      obtain ⟨h₁,h₂⟩ := mem_packs.mp hS
      refine mem_filter.mpr ⟨mem_packs.mpr ⟨insert_subset_insert a
        (h₁.trans (filter_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      intro i hi j hj hn
      rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
      · exact (hn rfl).elim
      · exact (mem_filter.mp (h₁ hj')).2
      · exact sym (mem_filter.mp (h₁ hi')).2
      · exact h₂ hi' hj' hn
    · intro S hS T hT h
      have hn : ∀ U ∈ packs R (A.filter (R a)), a ∉ U := fun U hU hua =>
        ha (mem_filter.mp ((mem_packs.mp hU).1 hua)).1
      simpa [hn S hS, hn T hT] using congrArg (fun U : Finset ι => U.erase a) h
    · intro S hS
      obtain ⟨hs,h⟩ := mem_filter.mp hS
      obtain ⟨h₁,h₂⟩ := mem_packs.mp hs
      refine ⟨S.erase a, mem_packs.mpr ⟨?_, h₂.mono (by simp)⟩, insert_erase h⟩
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      exact mem_filter.mpr ⟨(mem_insert.mp (h₁ hi)).resolve_left hne,
        h₂ h hi (Ne.symm hne)⟩
  rw [show countPacks R A = (packs R A).card from rfl, ← hno, ← hyes, add_comm,
    ← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _), filter_union_filter_neg_eq]
  rfl

/-- A family of mutually conflicting labels contributes one alternative per label. -/
lemma countPacks_choices (sym : Symmetric R) (hd : Disjoint A C)
    (hc : ∀ i ∈ C, ∀ j ∈ C, ¬ R i j) :
    countPacks R (A ∪ C) =
      countPacks R A + ∑ i ∈ C, countPacks R (A.filter (R i)) := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    have hn : i ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hd' := hd.mono_right (subset_insert i C)
    have hc' := fun j hj k hk => hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have he : C.filter (R i) = ∅ := by
      exact filter_eq_empty_iff.mpr fun j hj =>
        hc i (mem_insert_self _ _) j (mem_insert_of_mem hj)
    rw [union_insert, countPacks_insert sym (by simp [hn, hi]),
      filter_union, he, union_empty, ih hd' hc', sum_insert hi]
    omega

lemma countPacks_erase (sym : Symmetric R) (ha : a ∈ A) :
    countPacks R A =
      countPacks R (A.erase a) + countPacks R ((A.erase a).filter (R a)) := by
  simpa [insert_erase ha] using countPacks_insert (A := A.erase a) (a := a)
    sym (not_mem_erase a A)

/-- Lemma 2.2, with the stronger monotonicity lower bound. -/
lemma deletion_count (sym : Symmetric R) (A : Finset ι) (a : ι) :
    countPacks R (A.erase a) ≤ countPacks R A ∧
    countPacks R A ≤ 2 * countPacks R (A.erase a) := by
  refine ⟨countPacks_mono R (erase_subset _ _), ?_⟩
  by_cases ha : a ∈ A
  · rw [countPacks_erase sym ha, two_mul]
    exact Nat.add_le_add_left (countPacks_mono R (filter_subset _ _)) _
  · rw [erase_eq_of_not_mem ha]
    omega

lemma deletion_log (sym : Symmetric R) (A : Finset ι) (a : ι) :
    |logPacks R A - logPacks R (A.erase a)| ≤ Real.log 2 := by
  have hpos : (0 : ℝ) < countPacks R (A.erase a) := by
    exact_mod_cast countPacks_pos R (A.erase a)
  rw [abs_of_nonneg (sub_nonneg.mpr (logPacks_mono R (erase_subset _ _))), sub_le_iff_le_add]
  unfold logPacks
  rw [← Real.log_mul (by norm_num) hpos.ne']
  exact Real.log_le_log (by exact_mod_cast countPacks_pos R A)
    (by exact_mod_cast (deletion_count sym A a).2)

/-- Lemma 2.3 in abstract form. A pack avoiding the distinguished label may
contain any subset of the available witnesses, in addition to the outside pack. -/
lemma alternatives_count (sym : Symmetric R) (irr : Irreflexive R)
    (hW : B ⊆ A.erase a) (hpair : (B : Set ι).Pairwise R)
    (hcompat : ∀ i ∈ B, ∀ j, R a j → R i j) :
    2 ^ B.card * countPacks R ((A.erase a).filter (R a)) ≤ countPacks R (A.erase a) := by
  have hc : ∀ i ∈ B, ∀ j ∈ (A.erase a).filter (R a), R i j :=
    fun i hi j hj => hcompat i hi j (mem_filter.mp hj).2
  have hd : Disjoint B ((A.erase a).filter (R a)) :=
    disjoint_left.mpr fun i hi hj => irr i (hc i hi i hj)
  rw [← countPacks_pairwise hpair, ← countPacks_union sym hd hc]
  exact countPacks_mono R (union_subset hW (filter_subset _ _))

lemma alternatives_log (sym : Symmetric R) (irr : Irreflexive R)
    (ha : a ∈ A) (hW : B ⊆ A.erase a) (hpair : (B : Set ι).Pairwise R)
    (hcompat : ∀ i ∈ B, ∀ j, R a j → R i j) :
    0 ≤ logPacks R A - logPacks R (A.erase a) ∧
    logPacks R A - logPacks R (A.erase a) ≤ 1 / (2 : ℝ) ^ B.card := by
  refine ⟨sub_nonneg.mpr (logPacks_mono R (erase_subset _ _)), ?_⟩
  have h₁ : (0 : ℝ) < countPacks R A := by exact_mod_cast countPacks_pos R A
  have h₂ : (0 : ℝ) < countPacks R (A.erase a) := by
    exact_mod_cast countPacks_pos R (A.erase a)
  have h₃ : (2 : ℝ) ^ B.card * countPacks R ((A.erase a).filter (R a)) ≤
      countPacks R (A.erase a) := by
    exact_mod_cast alternatives_count sym irr hW hpair hcompat
  unfold logPacks
  rw [← Real.log_div h₁.ne' h₂.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [countPacks_erase sym ha, Nat.cast_add, add_div, div_self h₂.ne', add_comm, add_sub_cancel_right]
  apply (div_le_div_iff₀ h₂ (by positivity)).mpr
  simpa [mul_comm] using h₃

end
end FirstBatch.IV
