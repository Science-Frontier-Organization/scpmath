import FirstBatch.IV.Projection

/-! # Counting diagonal and incident boxes on a monotone partition -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable (φ : ℕ → ℕ) {A S : Config} {N L M d n i : ℕ}

lemma diagonal_card (hb : ∀ j < N, φ j < L) :
    (diagonal φ (window 0 N)).card ≤ ∑ j ∈ range L, (fiber φ N j).card ^ 2 := by
  have h : diagonal φ (window 0 N) ⊆
      (range L).biUnion (fun j => fiber φ N j ×ˢ fiber φ N j) := by
    intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨_,hx,hy⟩ := mem_window.mp he
    refine mem_biUnion.mpr ⟨φ e.2,mem_range.mpr (hb _ hy),?_⟩
    simp [fiber,he',hx.trans hy,hy]
  refine (card_le_card h).trans ?_
  simpa only [card_product,sq] using card_biUnion_le (s := range L)
    (t := fun j => fiber φ N j ×ˢ fiber φ N j)

lemma ends_subset (hb : ∀ j < N, φ j < L) (hA : A ⊆ window 0 N)
    (e : Edge) (he : e ∈ A) : ends φ e ⊆ range L := by
  obtain ⟨_,hx,hy⟩ := mem_window.mp (hA he)
  simp [ends,insert_subset_iff,hb _ hy,hb _ (hx.trans hy)]

lemma ends_card (e : Edge) : (ends φ e).card ≤ 2 := by
  by_cases h : φ e.1 = φ e.2 <;> simp [ends,h]

lemma incident_card {B : Finset ℕ}
    (h : ∀ e ∈ A, e.1 ∈ B ∧ e.2 ∈ B) (hB : B ⊆ range N) (i : ℕ) :
    (A.filter (fun e => i ∈ ends φ e)).card ≤ 2 * (fiber φ N i).card * B.card := by
  have hs : A.filter (fun e => i ∈ ends φ e) ⊆
      (fiber φ N i ×ˢ B) ∪ (B ×ˢ fiber φ N i) := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := h e he
    simp only [ends,mem_insert,mem_singleton] at hj
    rcases hj with hj | hj
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hB hx,hj.symm⟩,hy⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hB hy,hj.symm⟩⟩)
  refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
  rw [card_product,card_product,two_mul,add_mul,mul_comm B.card]

lemma base_mass (M : ℕ) (A : Config) :
    ∑ i ∈ A, (base M i:ℝ) ≤ (A.card:ℝ)/(M:ℝ)^2 := by
  rw [← mul_one_div,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => occupiedProb_le (by positivity)

lemma incident_mass {B : Finset ℕ}
    (h : ∀ e ∈ A, e.1 ∈ B ∧ e.2 ∈ B) (hB : B ⊆ range N) (M i : ℕ) :
    intensity (ends φ) (base M) A i ≤
      2 * cellWidth φ N M i * (B.card / (M:ℝ)) := by
  rw [intensity,← sum_filter]
  refine (base_mass _ _).trans ?_
  unfold cellWidth
  rw [show 2 * ((fiber φ N i).card / (M:ℝ)) * (B.card / (M:ℝ)) =
    (2*(fiber φ N i).card*B.card) / (M:ℝ)^2 by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast incident_card φ h hB i) (by positivity)

lemma diagonal_mass (hb : ∀ j < N, φ j < L) (M : ℕ) :
    ∑ e ∈ diagonal φ (window 0 N), (base M e:ℝ) ≤
      ∑ i ∈ range L, (cellWidth φ N M i)^2 := by
  refine (base_mass _ _).trans ?_
  simp only [cellWidth,div_pow,← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast diagonal_card φ hb) (by positivity)

lemma diagonal_restrict (hs : S ⊆ A) :
    diagonal φ S = S ∩ diagonal φ A := by
  ext i
  simp only [diagonal,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,hs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma diagonal_moment (A : Config) (M k : ℕ) :
    (bits (base M) A).avg (fun S => ((diagonal φ S).card:ℝ)^k) ≤
      ((∑ e ∈ diagonal φ A, (base M e:ℝ)) + k)^k := by
  have h : diagonal φ A ⊆ A := filter_subset _ _
  refine le_trans ?_ (card_moment _ _ _)
  rw [← avg_bits_restrict (base M) h]
  exact le_of_eq (FiniteLaw.avg_congr _ fun S hS => by
    rw [diagonal_restrict φ ((bits_atoms _).mp hS)])

end
end FirstBatch.IV.Grid
