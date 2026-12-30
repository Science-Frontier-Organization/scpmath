import FirstBatch.IV.CLTCollisionCells

/-! # Decoupling by colouring the cells

An ordered pair of distinct intervals incident to i survives whenever i
is red and the other two endpoint cells are blue. Those other cells may
coincide. In every case at least one eighth of all colourings suffice.
-/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section

def colours (n : ℕ) := (univ : Finset (Cell n)).powerset

def pairs (U : Set Plane) (C : Cloud) := (C.filter fun p => p ∈ U).offDiag

def twice (m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)

/-- The number of unordered pair-cell incidences, as in §5.5. -/
def J (b n : ℕ) (R : ℝ) (C : Cloud) : ℕ :=
  ∑ i : Cell n, (countIn (incident b R i) C).choose 2

def coloured (b : ℕ) {n : ℕ} (R : ℝ) (S : Finset (Cell n)) (C : Cloud) : ℝ :=
  ∑ i : Cell n, twice (countIn (packet b R S i) C)

variable {b n : ℕ} {R : ℝ} {i j k : Cell n} {C : Cloud} {z : Plane × Plane}

lemma colours_pos (n : ℕ) : 0 < (colours n).card := by
  rw [colours,card_powerset]
  positivity

lemma colour_count (hj : i ≠ j) (hk : i ≠ k) :
    (colours n).card ≤ 8 * ((colours n).filter fun S => i ∈ S ∧ j ∉ S ∧ k ∉ S).card := by
  let T := univ \ ({i,j,k} : Finset (Cell n))
  have h₀ (S : Finset (Cell n)) (hS : S ∈ T.powerset) :
      i ∉ S ∧ j ∉ S ∧ k ∉ S := by
    have h := mem_powerset.mp hS
    exact ⟨fun hi => (mem_sdiff.mp (h hi)).2 (by simp),
      fun hi => (mem_sdiff.mp (h hi)).2 (by simp),
      fun hi => (mem_sdiff.mp (h hi)).2 (by simp)⟩
  have h₁ : T.powerset.card ≤
      ((colours n).filter fun S => i ∈ S ∧ j ∉ S ∧ k ∉ S).card := by
    apply card_le_card_of_injOn (insert i)
    · intro S hS
      obtain ⟨_,a,c⟩ := h₀ S hS
      simp [colours,hj.symm,hk.symm,a,c]
    · intro S hS U hU h
      simpa only [erase_insert (h₀ S hS).1,erase_insert (h₀ U hU).1]
        using congrArg (fun V => V.erase i) h
  have h₂ : (univ : Finset (Cell n)).card ≤ T.card + 3 := by
    have h := card_sdiff_add_card_inter univ ({i,j,k} : Finset (Cell n))
    rw [univ_inter] at h
    have q := card_insert_le i ({j,k} : Finset (Cell n))
    have v := card_insert_le j ({k} : Finset (Cell n))
    rw [card_singleton] at v
    unfold T
    omega
  rw [colours,card_powerset]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans ?_
  rw [pow_add,Nat.mul_comm,← card_powerset]
  exact Nat.mul_le_mul_left 8 h₁

lemma twice_eq (m : ℕ) : twice m = 2 * (m.choose 2:ℝ) := by
  have h : m * (m-1) = 2 * m.choose 2 := by
    have e := Nat.descFactorial_eq_factorial_mul_choose m 2
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.mul_comm] at e
    exact e
  cases m with
  | zero => simp [twice]
  | succ m =>
    change ((m+1:ℕ):ℝ) * (((m+1:ℕ):ℝ)-1) = _
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (Nat.succ_pos _),← Nat.cast_mul,h]
    simp

lemma twice_nonneg (m : ℕ) : 0 ≤ twice m := by rw [twice_eq]; positivity

lemma coloured_nonneg (b : ℕ) (R : ℝ) (S : Finset (Cell n)) (C : Cloud) :
    0 ≤ coloured b R S C := sum_nonneg fun _ _ => twice_nonneg _

lemma pairs_card (U : Set Plane) (C : Cloud) :
    ((pairs U C).card:ℝ) = twice (countIn U C) := by
  rw [pairs,offDiag_card]
  change ((countIn U C * countIn U C - countIn U C:ℕ):ℝ) = _
  generalize countIn U C = m
  have h : m*m-m = m*(m-1) := by rw [Nat.mul_sub,Nat.mul_one]
  rw [h,Nat.cast_mul]
  cases m with
  | zero => simp [twice]
  | succ m => simp [twice]

lemma survivors (h : z ∈ pairs (incident b R i) C) :
    (colours n).card ≤ 8 * ((colours n).filter fun S => z ∈ pairs (packet b R S i) C).card := by
  obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp h
  obtain ⟨hp,h₁⟩ := mem_filter.mp h₁
  obtain ⟨hq,h₂⟩ := mem_filter.mp h₂
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h₁
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h₂
  have hij : i ≠ j := fun he => (link_spec hj).1 (congrArg Fin.val he)
  have hik : i ≠ k := fun he => (link_spec hk).1 (congrArg Fin.val he)
  refine (colour_count hij hik).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro S hS
  obtain ⟨hS,hi,hj',hk'⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hS,mem_offDiag.mpr
    ⟨mem_filter.mpr ⟨hp,packet_mem.mpr ⟨hi,j,hj',hj⟩⟩,
      mem_filter.mpr ⟨hq,packet_mem.mpr ⟨hi,k,hk',hk⟩⟩,hn⟩⟩

lemma cell_count (b : ℕ) (R : ℝ) (i : Cell n) (C : Cloud) :
    (colours n).card * (pairs (incident b R i) C).card ≤
      8 * ∑ S ∈ colours n, (pairs (packet b R S i) C).card := by
  let D := pairs (incident b R i) C
  let K := fun S => pairs (packet b R S i) C
  have hs (S) : K S ⊆ D := by
    apply offDiag_mono
    intro p hp
    obtain ⟨a,c⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,packet_subset _ _ _ _ c⟩
  calc
    _ = ∑ _ ∈ D, (colours n).card := by simp [D,Nat.mul_comm]
    _ ≤ ∑ z ∈ D, 8 * ((colours n).filter fun S => z ∈ K S).card :=
      sum_le_sum fun _ hz => survivors hz
    _ = _ := by
      simp only [Finset.card_filter,← Finset.mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun S _ => ?_
      rw [← card_filter]
      have he : D.filter (fun z => z ∈ K S) = K S := by
        ext z
        exact mem_filter.trans ⟨And.right,fun h => ⟨hs S h,h⟩⟩
      rw [he]

end
end FirstBatch.IV.Poisson.Collision
