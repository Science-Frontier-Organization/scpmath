import FirstBatch.IV.NestedRaster
import FirstBatch.IV.RasterDominated
import FirstBatch.IV.DeleteFine

/-! # Rounding the physical observation time costs only the hits in thin strips -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid Poisson

variable {b n m M q : ℕ}

def stripe (b n q m : ℕ) : Config :=
  range (horizon b n * (mesh b n*q)) ×ˢ
  Ico (atCell (mesh b n*q) (clock b (m+1))) (mark b (mesh b n) (m+1)*q)

def stripes (b n q : ℕ) : Config := (range (n+1)).biUnion (stripe b n q)

def stripeCost (b n q : ℕ) (S : Config) : ℝ := (S ∩ stripes b n q).card

lemma stripeCost_nonneg (b n q : ℕ) (S : Config) : 0 ≤ stripeCost b n q S := Nat.cast_nonneg _

lemma restrict_clock (hM : 0 < M) (b i q : ℕ) :
    atCell (M*q) (clock b i) ≤ mark b M i * q ∧
    mark b M i * q ≤ atCell (M*q) (clock b i) + i*q := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mp (mark_lower b hM i)
  have h₂ := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mp (mark_upper b hM i)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h₂
  constructor
  · apply Nat.floor_le_of_le
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm _ (clock b i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg q)
  · have h₃ := Nat.lt_floor_add_one (((M*q:ℕ):ℝ) * clock b i)
    have h₄ : ((mark b M i * q:ℕ):ℝ) <
        ((atCell (M*q) (clock b i) + i*q + 1:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_mul]
      unfold atCell
      refine (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg q)).trans_lt ?_
      rw [add_mul,show clock b i * M * q = ((M*q:ℕ):ℝ) * clock b i by push_cast; ring]
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h₄)

lemma stripe_card (b n q : ℕ) (hm : m ∈ range (n+1)) :
    (stripe b n q m).card ≤ (horizon b n * (mesh b n*q)) * ((n+1)*q) := by
  rw [stripe,card_product,card_range,Nat.card_Ico]
  have hi : m+1 ≤ n+1 := mem_range.mp hm
  have h := (restrict_clock (mesh_pos b n) b (m+1) q).2
  exact Nat.mul_le_mul_left _ ((Nat.sub_le_iff_le_add'.mpr h).trans (Nat.mul_le_mul_right q hi))

lemma stripes_card (b n q : ℕ) : (stripes b n q).card ≤ (mesh b n*q)^2 := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun m hm => stripe_card b n q hm).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  calc
    _ = ((n+1)^2*horizon b n) * mesh b n * q^2 := by ring
    _ ≤ mesh b n * mesh b n * q^2 := by gcongr; exact mesh_area b n
    _ = _ := by ring

lemma stripe_delete (b n q : ℕ) (S : Config) (hm : m ≤ n) :
    let T := S ∩ window 0 (mark b (mesh b n) (m+1)*q)
    0 ≤ Grid.F T - part (mesh b n*q) (clock b (m+1)) S ∧
    Grid.F T - part (mesh b n*q) (clock b (m+1)) S ≤ stripeCost b n q S := by
  have hl := (restrict_clock (mesh_pos b n) b (m+1) q).1
  have hr := mark_bound b (mesh_length b n) (Nat.succ_le_succ hm)
  apply F_subset_loss (inter_subset_inter (Subset.refl S) (window_mono le_rfl hl))
  intro i hi
  obtain ⟨hi,hw⟩ := mem_inter.mp hi
  obtain ⟨h₀,h₁,h₂⟩ := mem_window.mp hw
  by_cases hu : i.2 < atCell (mesh b n*q) (clock b (m+1))
  · exact mem_union_left _ (mem_inter.mpr ⟨hi,mem_window.mpr ⟨h₀,h₁,hu⟩⟩)
  · have h₃ := h₁.trans (h₂.trans_le (Nat.mul_le_mul_right q hr))
    rw [mul_assoc] at h₃
    exact mem_union_right _ (mem_inter.mpr ⟨hi,mem_biUnion.mpr
      ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),mem_product.mpr
        ⟨mem_range.mpr h₃,mem_Ico.mpr ⟨le_of_not_gt hu,h₂⟩⟩⟩⟩)

lemma stripe_moment (b n : ℕ) (hq : 0 < q) (k : ℕ) :
    (law (mesh b n*q) (horizon b n)).avg (fun S => stripeCost b n q S ^ k) ≤
      (1+(k:ℝ))^k := by
  let M := mesh b n * q
  let A := window 0 (horizon b n * M)
  let T := A ∩ stripes b n q
  have hM : 0 < (M:ℝ) := by exact_mod_cast Nat.mul_pos (mesh_pos b n) hq
  have h₀ : 0 ≤ ∑ i ∈ T, (base M i:ℝ) := sum_nonneg fun i _ => (base M i).property.1
  have h₁ : ∑ i ∈ T, (base M i:ℝ) ≤ 1 := by
    refine (sum_le_sum (s := T) fun i _ => occupiedProb_le (by positivity : 0 ≤ 1/(M:ℝ)^2)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
    exact_mod_cast (card_le_card (show T ⊆ stripes b n q from inter_subset_right)).trans
      (stripes_card b n q)
  have hs := card_moment (base M) T k
  rw [← avg_bits_restrict (base M) (show T ⊆ A from inter_subset_left)] at hs
  have he (S : Config) (hS : S ∈ (bits (base M) A).atoms) :
      stripeCost b n q S ^ k = ((S ∩ T).card:ℝ)^k := by
    unfold stripeCost T
    rw [← inter_assoc,inter_eq_left.mpr ((bits_atoms _).mp hS)]
  exact ((bits (base M) A).avg_congr he).trans_le
    (hs.trans (pow_le_pow_left₀ (by positivity) (add_le_add h₁ le_rfl) _))

end
end FirstBatch.IV.ClockGrid
