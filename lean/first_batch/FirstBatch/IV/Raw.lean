import FirstBatch.IV.Slots
import FirstBatch.IV.Projection

/-! # The joint law of occupied slot–target boxes -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

abbrev Label (b : ℕ) := Index b × ℕ

variable {b n : ℕ} {R : ℝ} {P : FiniteLaw (State b)} {x : State b}
  {s : Index b} {j : ℕ} {T : Finset (Label b)}

def bank (b n : ℕ) (R : ℝ) := (slots b n ×ˢ range n).filter (fun e => e.2 ∈ targets R e.1)
def raw (n : ℕ) (R : ℝ) (x : State b) :=
  (bank b n R).filter (fun e => e.2 ∈ (x e.1).1)

def rawRate (e : Label b) : ℝ := 1 / (e.1.1+1:ℝ)
def rawProb (b : ℕ) : Chances (Label b) := occupiedProb ∘ rawRate

lemma target_lt (hs : s ∈ slots b n) (hj : j ∈ targets R s) : j < n := by
  have h : s.1 < n := (mem_slots _ _ _).mp hs
  exact (mem_range.mp (targets_subset R s hj)).trans_le h

@[simp] lemma mem_bank : (s,j) ∈ bank b n R ↔ s ∈ slots b n ∧ j ∈ targets R s := by
  rw [bank,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,target_lt h.1 h.2⟩,h.2⟩⟩

lemma raw_subset (n : ℕ) (R : ℝ) (x : State b) : raw n R x ⊆ bank b n R := filter_subset _ _

lemma valid.mem_raw (h : valid n R x) :
    (s,j) ∈ raw n R x ↔ s ∈ slots b n ∧ j ∈ (x s).1 := by
  rw [raw,mem_filter,mem_bank]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,h.boxes h'.1 h'.2⟩,h'.2⟩⟩

def slice (n : ℕ) (T : Finset (Label b)) (s : Index b) :=
  (range n).filter (fun j => (s,j) ∈ T)

lemma slice_subset (ht : T ⊆ bank b n R) (s : Index b) : slice n T s ⊆ targets R s :=
  fun _ hj => (mem_bank.mp (ht (mem_filter.mp hj).2)).2

lemma prod_slice (ht : T ⊆ bank b n R) (f : Label b → ℝ) :
    (∏ s ∈ slots b n, ∏ j ∈ slice n T s, f (s,j)) = ∏ e ∈ T, f e := by
  have h : (slots b n ×ˢ range n).filter (· ∈ T) = T := by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp fun hi => (mem_filter.mp (ht hi)).1
  have he := prod_filter (s := slots b n ×ˢ range n) (· ∈ T) f
  rw [h,prod_product] at he
  simp only [slice,prod_filter]
  exact he.symm

lemma empty_raw (ht : T ⊆ bank b n R) (x : State b) :
    emptyBox T (raw n R x) =
      ∏ s ∈ slots b n, emptyBox (slice n T s) (x s).1 := by
  unfold emptyBox
  by_cases h : raw n R x ∩ T = ∅
  · rw [if_pos h]
    symm
    apply prod_eq_one
    intro s _
    apply if_pos
    apply eq_empty_of_forall_not_mem
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    have ht' := (mem_filter.mp hj').2
    have h' : (s,j) ∈ raw n R x ∩ T := mem_inter.mpr
      ⟨mem_filter.mpr ⟨ht ht',hj⟩,ht'⟩
    simp [h] at h'
  · rw [if_neg h]
    obtain ⟨⟨s,j⟩,he⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨hr,ht'⟩ := mem_inter.mp he
    obtain ⟨hs,hj⟩ := mem_bank.mp (ht ht')
    have h' : j ∈ (x s).1 ∩ slice n T s := mem_inter.mpr
      ⟨(mem_filter.mp hr).2,mem_filter.mpr ⟨mem_range.mpr (target_lt hs hj),ht'⟩⟩
    exact (prod_eq_zero hs (if_neg (nonempty_iff_ne_empty.mp ⟨j,h'⟩))).symm

lemma avg_raw_empty (h : Coupled b n R P) (ht : T ⊆ bank b n R) :
    P.avg (fun x => emptyBox T (raw n R x)) = ∏ e ∈ T, (1 - (rawProb b e:ℝ)) := by
  simp_rw [empty_raw ht]
  rw [h.factor (fun s z => emptyBox (slice n T s) z.1),
    ← prod_slice ht (fun e => 1 - (rawProb b e:ℝ))]
  refine prod_congr rfl fun s _ => ?_
  rw [localLaw,draw,FiniteLaw.avg_pair_fst _ _ (emptyBox _),occ,
    avg_emptyBox _ (slice_subset ht s)]
  simp [chance,rawProb,rawRate]

/-- Even jointly over all rows and slots, every raw occupation bit is
independent, with exactly the prescribed avoidance probability. -/
theorem raw_law (h : Coupled b n R P) (f : Finset (Label b) → ℝ) :
    P.avg (fun x => f (raw n R x)) =
      (bits (rawProb b) (bank b n R)).avg f := by
  apply law_of_avoidance (X := raw n R) (Y := id) (A := bank b n R)
    (fun _ _ => raw_subset _ _ _) (fun _ hs => (bits_atoms _).mp hs)
  intro T ht
  exact (avg_raw_empty h ht).trans (avg_emptyBox _ ht).symm

end
end FirstBatch.IV.Slot
