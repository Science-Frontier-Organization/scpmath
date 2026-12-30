import FirstBatch.III.Blocks
import Mathlib.Logic.Equiv.Sum

/-! # Invertible binary linear recodings and the dimension of the shorter cube -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d a n : ℕ}

abbrev Encoding (d : ℕ) := Word d ≃ₗ[Bit] Word d

def original (d : ℕ) : Encoding d := LinearEquiv.refl _ _

def parityLinear (d : ℕ) : Word d →ₗ[Bit] Bit where
  toFun := parity
  map_add' := parity_add
  map_smul' b x := by rcases bit_cases b with rfl | rfl <;> simp

def mask (E : Encoding d) : Word (d+1) := fun i => parity (E (pref i))

def blockSize (E : Encoding d) (b : Bit) : ℕ :=
  (univ.filter fun i => mask E i = b).card

def dimension (E : Encoding d) : ℕ := max (blockSize E 0) (blockSize E 1) - 1

theorem mask_parity (E : Encoding d) (y : Word d) :
    parity (E y) = ∑ i, D 1 y i * mask E i := by
  have h := congrArg (fun x => parityLinear d (E x)) (assemble_D 1 y)
  simp only [assemble, map_sum, map_smul, smul_eq_mul] at h
  exact h.symm

@[simp] theorem mask_zero (E : Encoding d) : mask E 0 = 0 := by simp [mask]

theorem blockSize_pos (E : Encoding d) (hd : 0 < d) (b : Bit) : 0 < blockSize E b := by
  apply card_pos.mpr
  rcases bit_cases b with rfl | rfl
  · exact ⟨0, mem_filter.mpr ⟨mem_univ _, mask_zero E⟩⟩
  by_contra hn
  have hz (i) : mask E i = 0 := by
    rcases bit_cases (mask E i) with h | h
    · exact h
    · exact (hn ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).elim
  have h := mask_parity E (E.symm (unit ⟨0,hd⟩))
  simp [hz] at h

theorem blockSize_sum (E : Encoding d) :
    blockSize E 0 + blockSize E 1 = d + 1 := by
  simp only [blockSize, card_filter, ← sum_add_distrib]
  have he (i) : (if mask E i = 0 then 1 else 0) +
      (if mask E i = 1 then 1 else 0) = (1 : ℕ) := by
    rcases bit_cases (mask E i) with h | h <;> simp [h]
  simp only [he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem dimension_lower (E : Encoding d) : d / 2 ≤ dimension E := by
  have := blockSize_sum E
  unfold dimension
  omega

/-- The parity of a prefix is its length modulo two. -/
theorem parity_pref (i : Fin (d+1)) : parity (pref i) = (i.val : Bit) := by
  let S := univ.filter (fun j : Fin d => j.val < i.val)
  have hs : S.card = (univ : Finset (Fin i.val)).card := by
    refine card_bij (fun j hj => ⟨j.val, (mem_filter.mp hj).2⟩) (fun _ _ => mem_univ _) ?_ ?_
    · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val i.val) he)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
  rw [card_univ, Fintype.card_fin] at hs
  unfold parity pref
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hs]

private theorem odd_count (n : ℕ) :
    (∑ i : Fin n, if i.val % 2 = 1 then 1 else 0) = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.coe_castSucc, ih]
    split <;> omega

theorem original_sizes (d : ℕ) :
    blockSize (original d) 1 = (d+1)/2 ∧ blockSize (original d) 0 = d/2 + 1 := by
  have he (i : Fin (d+1)) : mask (original d) i = 1 ↔ i.val % 2 = 1 := by
    change parity (pref i) = 1 ↔ _
    rw [parity_pref, ← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast]
    rfl
  have ho : blockSize (original d) 1 = (d+1)/2 := by
    simp only [blockSize, card_filter, he, odd_count]
  exact ⟨ho, by have := blockSize_sum (original d); omega⟩

@[simp] theorem original_dimension (d : ℕ) : dimension (original d) = d/2 := by
  unfold dimension
  obtain ⟨h1,h0⟩ := original_sizes d
  omega

theorem original_minimizes (E : Encoding d) : Λ d ≤ loss (dimension E) :=
  loss_mono (dimension_lower E)

/-- On odd difference strings, the two block parities are complementary. -/
theorem Layout.color_of_mask (L : Layout d a n) (E : Encoding d) (b : Bit)
    (hu : ∀ i, mask E (L.index (.inl i)) = b+1)
    (hv : ∀ i, mask E (L.index (.inr i)) = b) (y : Word d) :
    L.color y = parity (E y) + b := by
  have h := Equiv.sum_comp L.index (fun i => D 1 y i * mask E i)
  rw [Fintype.sum_sum_type, ← mask_parity] at h
  rcases bit_cases b with rfl | rfl
  · simp only [hu, hv, zero_add, mul_one, mul_zero, sum_const_zero, add_zero] at h
    rw [add_zero]
    exact h
  · simp only [hu, hv, bit_double, mul_zero, mul_one, sum_const_zero, zero_add] at h
    change parity (L.V 1 y) = parity (E y) at h
    rw [← h, L.parity_V, add_comm (1 : Bit) (L.color y), bit_twice]

private theorem other_bit : ∀ x b : Bit, x ≠ b+1 ↔ x = b := by decide

/-- Arrange the shorter and longer fibers of the parity mask contiguously.
`b` specifies whether the parity labels have to be interchanged. -/
theorem arrange (E : Encoding d) (hd : 0 < d) (b : Bit)
    (ho : blockSize E (b+1) ≤ blockSize E b) :
    ∃ a, ∃ L : Layout d a (dimension E), ∀ y, L.color y = parity (E y) + b := by
  let P := fun i => mask E i = b+1
  let a := blockSize E (b+1) - 1
  let n := dimension E
  have ha : a+1 = blockSize E (b+1) :=
    Nat.sub_add_cancel (blockSize_pos E hd _)
  have hn : n+1 = blockSize E b := by
    have hp := blockSize_pos E hd b
    unfold n dimension
    rcases bit_cases b with rfl | rfl <;> simp only [zero_add, bit_double] at ho <;> omega
  let eu : Fin (a+1) ≃ {i // P i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ha, Fintype.card_subtype]
    rfl)
  let ev : Fin (n+1) ≃ {i // ¬P i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, hn, Fintype.card_subtype]
    simp only [P, other_bit, blockSize])
  let L : Layout d a n :=
    ⟨(Equiv.sumCongr eu ev).trans (Equiv.sumCompl P), by omega⟩
  refine ⟨a, L, L.color_of_mask E b ?_ ?_⟩
  · exact fun i => (eu i).2
  · exact fun i => (other_bit _ _).mp (ev i).2

theorem recoded_layout (E : Encoding d) (hd : 0 < d) :
    ∃ a, ∃ L : Layout d a (dimension E), ∃ b, ∀ y, L.color y = parity (E y) + b := by
  have hh : ∃ b : Bit, blockSize E (b+1) ≤ blockSize E b := by
    rcases le_total (blockSize E 1) (blockSize E 0) with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨b,hb⟩ := hh
  obtain ⟨a,L,hL⟩ := arrange E hd b hb
  exact ⟨a,L,b,hL⟩

theorem original_layout (hd : 0 < d) :
    ∃ a, ∃ L : Layout d a (d/2), ∀ y, L.color y = parity y := by
  have h : blockSize (original d) (0+1) ≤ blockSize (original d) 0 := by
    rw [zero_add, (original_sizes d).1, (original_sizes d).2]
    omega
  have he := arrange (original d) hd 0 h
  rw [original_dimension] at he
  simpa [original] using he

end FirstBatch.III
