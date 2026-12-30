import FirstBatch.IV.CLTCollisionCount

/-! # A deterministic Jensen estimate for the collision count -/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section

def mass (n : ℕ) := ((colours n).card:ℝ)⁻¹

lemma mass_pos (n : ℕ) : 0 < mass n := inv_pos.mpr (Nat.cast_pos.mpr (colours_pos n))

lemma mass_total (n : ℕ) : (∑ _ ∈ colours n, mass n) = 1 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (colours_pos n)
  rw [sum_const,nsmul_eq_mul,mass,mul_inv_cancel₀ hp.ne']

lemma averaged_count (b n : ℕ) (R : ℝ) (C : Cloud) :
    (J b n R C:ℝ) ≤ 4 * ∑ S ∈ colours n, mass n * coloured b R S C := by
  have h := sum_le_sum (s := (univ : Finset (Cell n))) (fun i _ => cell_count b R i C)
  rw [← mul_sum,← mul_sum,sum_comm] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  simp only [pairs_card] at h'
  have h₁ : (∑ i : Cell n, twice (countIn (incident b R i) C)) = 2 * (J b n R C:ℝ) := by
    simp only [twice_eq,J,Nat.cast_sum,mul_sum]
  rw [h₁] at h'
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (colours_pos n)
  rw [← mul_sum,mass,← mul_assoc,mul_comm (4:ℝ),mul_assoc,← div_eq_inv_mul]
  exact (le_div_iff₀ hp).mpr (by unfold coloured; linarith)

theorem averaged_power (b n : ℕ) (R : ℝ) (C : Cloud) (k : ℕ) :
    (J b n R C:ℝ)^k ≤ 4^k * ∑ S ∈ colours n, mass n * coloured b R S C ^ k := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (averaged_count b n R C) k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := fun S => coloured b R S C)
      (fun _ _ => (mass_pos n).le) (mass_total n) (fun _ _ => coloured_nonneg ..)

/-- Mark all intervals whose incident count is at least two somewhere. -/
def removed (b n : ℕ) (R : ℝ) (C : Cloud) : Cloud :=
  univ.biUnion fun i : Cell n =>
    if 2 ≤ countIn (incident b R i) C then C.filter (fun p => p ∈ incident b R i) else ∅

lemma degree_le (d : ℕ) (h : 2 ≤ d) : d ≤ 2 * d.choose 2 := by
  have e := Nat.descFactorial_eq_factorial_mul_choose d 2
  rw [Nat.descFactorial_succ,Nat.descFactorial_one] at e
  exact (Nat.le_mul_of_pos_left d (by omega : 0 < d-1)).trans_eq e

theorem removed_le (b n : ℕ) (R : ℝ) (C : Cloud) :
    (removed b n R C).card ≤ 2 * J b n R C := by
  unfold removed J
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  split
  · exact degree_le _ (by assumption)
  · simp

theorem survivor_unique {b n : ℕ} {R : ℝ} {C : Cloud} {i : Cell n} {p q : Plane}
    (hp : p ∈ C \ removed b n R C) (hq : q ∈ C)
    (a : p ∈ incident b R i) (c : q ∈ incident b R i) : p = q := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have h : countIn (incident b R i) C ≤ 1 := by
    by_contra! h'
    exact hn (mem_biUnion.mpr ⟨i,mem_univ _,by
      rw [if_pos (show 2 ≤ countIn (incident b R i) C from h')]
      exact mem_filter.mpr ⟨hp,a⟩⟩)
  exact card_le_one.mp h _ (mem_filter.mpr ⟨hp,a⟩) _ (mem_filter.mpr ⟨hq,c⟩)

end
end FirstBatch.IV.Poisson.Collision
