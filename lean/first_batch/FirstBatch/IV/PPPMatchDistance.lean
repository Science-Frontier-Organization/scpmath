import FirstBatch.IV.PPPMatchGood

/-! # Deterministic cost of one marked slot and exact reindexing -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset Discrepancy
open scoped Classical
noncomputable section

variable {b i n : ℕ} {R : ℝ} {x : Draw}

def oneAt (u r : ℕ × ℕ) : ℝ := if u = r then 1 else 0

lemma oneAt_nonneg (u r : ℕ × ℕ) : 0 ≤ oneAt u r := by
  unfold oneAt
  split <;> norm_num

lemma oneAt_sum (u : ℕ × ℕ) (s : Finset (ℕ × ℕ)) :
    ∑ r ∈ s, oneAt u r = if u ∈ s then 1 else 0 := by simp [oneAt]

lemma part_first (hg : good b i R x) (h : 0 < count x.1) (r : ℕ × ℕ) :
    oneAt (i,pointer b x) r ≤ part b x r := by
  rw [oneAt]
  split
  next he =>
    subst r
    have hp := (hg.2.2 (bit_of_pos h)).2
    have hx : 0 ∈ range (row x).1 := mem_range.mpr h
    have h₀ : PPP.hit (box b i (pointer b x)) ((row x).2 0) = 1 := if_pos hp
    have h₁ : 1 ≤ PPP.rowTally (box b i (pointer b x)) (row x) :=
      h₀.ge.trans (single_le_sum (f := fun k => PPP.hit (box b i (pointer b x)) ((row x).2 k))
        (fun _ _ => Nat.zero_le _) hx)
    change (1:ℝ) ≤ (PPP.rowTally (box b i (pointer b x)) (row x) : ℝ)
    exact_mod_cast h₁
  next => exact part_nonneg _ _ _

theorem slot_distance (hb : 0 < b) (hi : i ∈ Icc 1 n) (hg : good b i R x) :
    ∑ r ∈ pairs b n R, |oneAt (i,pointer b x) r - part b x r| ≤ gap x.1 := by
  rcases Nat.eq_zero_or_pos (count x.1) with h | h
  · have hz (r : ℕ × ℕ) : part b x r = 0 := by
      change x.1.1 = 0 at h
      simp [part,PPP.rowTally,row,h]
    simp only [hz,sub_zero,abs_of_nonneg (oneAt_nonneg _ _)]
    rw [oneAt_sum,gap_of_zero h,← bit_of_zero h]
    cases hx : bit x.1
    · have hn : (i,pointer b x) ∉ pairs b n R :=
        fun ht => hg.2.1 hx (pair_mem.mp ht).2
      simp [hn]
    · split <;> norm_num
  · have h₀ (r) := sub_nonpos.mpr (part_first hg h r)
    have hm : (i,pointer b x) ∈ pairs b n R := pair_mem.mpr ⟨hi,(hg.2.2 (bit_of_pos h)).1⟩
    simp only [abs_of_nonpos (h₀ _),neg_sub]
    rw [sum_sub_distrib,oneAt_sum,if_pos hm,gap_of_pos h]
    exact sub_le_sub (part_sum hb _ x) le_rfl

def shift (s : ℕ × Fin b) := (s.1+1,s.2.val+1)

lemma shift_injective (b : ℕ) : Function.Injective (shift (b := b)) :=
  fun _ _ h => index_injective b (congrArg Sum.inl h)

lemma shift_slots (b n : ℕ) :
    (FirstBatch.IV.slots b n).image shift = Discrepancy.slots b n := by
  ext ⟨i,r⟩
  rw [mem_image,Discrepancy.slots,mem_product,mem_Icc,mem_Icc]
  constructor
  · rintro ⟨⟨j,s⟩,h,he⟩
    rw [FirstBatch.IV.mem_slots] at h
    simp only [shift,Prod.mk.injEq] at he
    omega
  · rintro ⟨⟨hi,hi'⟩,⟨hr,hr'⟩⟩
    refine ⟨(i-1,⟨r-1,by omega⟩),?_,?_⟩
    · rw [FirstBatch.IV.mem_slots]
      omega
    · simp [shift,Nat.sub_add_cancel hi,Nat.sub_add_cancel hr]

lemma original_sum (b n : ℕ) (ω : Joint) (r : ℕ × ℕ) :
    (items (original b n) (box b r.1 r.2) ω.1 : ℝ) =
      ∑ s ∈ FirstBatch.IV.slots b n, part b (ω.1 (index s)) r := by
  rw [items,original,sum_map,← shift_slots,sum_image (shift_injective b).injOn,Nat.cast_sum]
  rfl

lemma cost₁_sum (b n : ℕ) (ω : Joint) :
    cost₁ b n ω = ∑ s ∈ FirstBatch.IV.slots b n, gap (ω.1 (index s)).1 := by
  rw [cost₁,T₁,total,← shift_slots,sum_image (shift_injective b).injOn]
  rfl

lemma dCount_sum (x : FirstBatch.IV.Sample b) (n : ℕ) (r : ℕ × ℕ) :
    (dCount x n r:ℝ) =
      ∑ s ∈ FirstBatch.IV.slots b n, oneAt (s.1+1,(x s).val) r := by
  rw [dCount,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold oneAt
  split <;> simp

end
end FirstBatch.IV.Poisson.Marked
