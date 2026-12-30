import FirstBatch.IV.Fiber
import FirstBatch.IV.GridStats

/-! # Coupling two spacings by grouping consecutive fine cells -/

open Finset

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n k L : ℕ}

def group (k : ℕ) (i : ℕ) := i / k

lemma group_mono (k : ℕ) : Monotone (group k) := fun _ _ h => Nat.div_le_div_right h

lemma group_lt (hk : 0 < k) {i : ℕ} (hi : i < n*(M*k)) :
    group k i < n*M := by
  rw [group,Nat.div_lt_iff_lt_mul hk,mul_assoc]
  exact hi

lemma group_fiber (hk : 0 < k) {i : ℕ} (hi : i < L) :
    fiber (group k) (L*k) i = Ico (i*k) ((i+1)*k) := by
  ext j
  rw [fiber,mem_filter,mem_range,group,mem_Ico,← Nat.le_div_iff_mul_le hk,
    ← Nat.div_lt_iff_lt_mul hk,← Nat.div_lt_iff_lt_mul hk]
  omega

lemma group_width (hk : 0 < k) {i : ℕ} (hi : i < n*M) :
    cellWidth (group k) (n*(M*k)) (M*k) i = 1/(M:ℝ) := by
  rw [cellWidth,← mul_assoc,group_fiber hk hi,Nat.card_Ico,add_mul,one_mul,
    Nat.add_sub_cancel_left,Nat.cast_mul]
  have hm : 0 < M := by by_contra! h; simp [show M = 0 by omega] at hi
  field_simp; ring

def down (M n k : ℕ) (S : Config) := project (group k) (n*M) S

/-- Every coarse observable has the correct law under projection. -/
theorem avg_down (hk : 0 < k) (M n : ℕ) (f : Config → ℝ) :
    (law (M*k) n).avg (fun S => f (down M n k S)) = (law M n).avg f := by
  unfold law down
  rw [avg_project _ (group_mono k)]
  apply avg_bits_congr
  intro e he
  obtain ⟨_,h₁,h₂⟩ := mem_window.mp he
  simp only [cellLaw,base,group_width hk (h₁.trans h₂),group_width hk h₂]
  congr 1
  ring

lemma diagonal_refine (hk : 0 < k) (hM : 0 < M) (n : ℕ) :
    ∑ i ∈ diagonal (group k) (window 0 (n*(M*k))), (base (M*k) i:ℝ) ≤ (n:ℝ)/M := by
  refine (diagonal_mass (group k) (L := n*M) (fun _ hi => group_lt hk hi) _).trans ?_
  calc
    _ = ∑ _i ∈ range (n*M), (1/(M:ℝ))^2 :=
      sum_congr rfl fun _ hi => by rw [group_width hk (mem_range.mp hi)]
    _ ≤ (n:ℝ)/M := by
      apply le_of_eq
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul]
      field_simp; ring

lemma intensity_refine (hk : 0 < k) (M n : ℕ) (i : ℕ) (hi : i ∈ range (n*M)) :
    intensity (ends (group k)) (base (M*k)) (window 0 (n*(M*k))) i ≤ 2*n/(M:ℝ) := by
  have h (e) (he : e ∈ window 0 (n*(M*k))) :
      e.1 ∈ range (n*(M*k)) ∧ e.2 ∈ range (n*(M*k)) := by
    obtain ⟨_,h₁,h₂⟩ := mem_window.mp he
    exact ⟨mem_range.mpr (h₁.trans h₂),mem_range.mpr h₂⟩
  refine (incident_mass _ h (Subset.refl _) _ _).trans ?_
  rw [group_width hk (mem_range.mp hi),card_range,Nat.cast_mul,Nat.cast_mul]
  by_cases hM : M = 0
  · simp [hM]
  · exact le_of_eq (by field_simp)

lemma intensity_sq_refine (hk : 0 < k) (hM : 0 < M) (n : ℕ) :
    ∑ i ∈ range (n*M),
      (intensity (ends (group k)) (base (M*k)) (window 0 (n*(M*k))) i)^2 ≤
      4*(n:ℝ)^3 / M := by
  calc
    _ ≤ ∑ _i ∈ range (n*M), (2*(n:ℝ)/M)^2 := by
      refine sum_le_sum fun i hi => pow_le_pow_left₀ (intensity_nonneg _ _ _ _)
        (intensity_refine hk M n i hi) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul]
      field_simp
      ring

end
end FirstBatch.IV.Grid
