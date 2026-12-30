import FirstBatch.IV.Annealed
import FirstBatch.IV.Entropy

/-! # Variance mass of a short strip and positivity of the mean rate -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n : ℕ} {e : Edge}

def strip (M n : ℕ) :=
  (window 0 (n*M)).filter (fun e => e.2 + 1 ≤ e.1 + 2*M)

lemma strip_subset (M n : ℕ) : strip M n ⊆ window 0 (n*M) := filter_subset _ _

lemma strip_card (M n : ℕ) : n * M^2 ≤ (strip M (n+1)).card := by
  let I := range (n*M) ×ˢ range M
  let f : Edge → Edge := fun x => (x.1,x.1+x.2+1)
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [f,Prod.mk.injEq] at *
    omega
  have hi : I.image f ⊆ strip M (n+1) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
    simp only [I,mem_product,mem_range] at hij
    simp only [strip,mem_filter,mem_window,f,add_mul,one_mul]
    omega
  have h := card_le_card hi
  rw [card_image_of_injective _ hf] at h
  simpa [I,sq,mul_assoc] using h

lemma base_eq (M : ℕ) (e : Edge) : (base M e:ℝ) = 1 - Real.exp (-(1/(M:ℝ)^2)) :=
  occupiedProb_eq (by positivity)

lemma base_interior (hM : 0 < M) : InteriorProb (base M) := by
  intro i
  refine ⟨occupiedProb_pos (by positivity),?_⟩
  rw [base_eq]
  exact sub_lt_self _ (Real.exp_pos _)

lemma bitVar_base (hM : 0 < M) (e : Edge) :
    Real.exp (-2) / (M:ℝ)^2 ≤ bitVar (base M) e := by
  have h : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  let w := 1/(M:ℝ)^2
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := by
    unfold w
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₁ : w * Real.exp (-w) ≤ 1 - Real.exp (-w) := by
    have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp w) (Real.exp_pos (-w)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h₂
    linarith
  rw [bitVar,base_eq,sub_sub_cancel]
  calc
    _ = w * Real.exp (-2) := by unfold w; ring
    _ ≤ w * Real.exp (-w + -w) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hw
    _ ≤ _ := by
      rw [Real.exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

lemma strip_variance (hM : 0 < M) (n : ℕ) :
    (n:ℝ) * Real.exp (-2) ≤ ∑ i ∈ strip M (n+1), bitVar (base M) i := by
  have h : (n:ℝ)*M^2 ≤ (strip M (n+1)).card := by exact_mod_cast strip_card M n
  calc
    _ = (n:ℝ)*M^2 * (Real.exp (-2) / (M:ℝ)^2) := by field_simp; ring
    _ ≤ ((strip M (n+1)).card:ℝ) * (Real.exp (-2) / (M:ℝ)^2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = ∑ _i ∈ strip M (n+1), Real.exp (-2) / (M:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => bitVar_base hM i

lemma mean_two (hM : 0 < M) : Real.log 2 / 2 ≤ mean M 2 := by
  let P := law M 2
  have he : P.avg (fun S => if S = ∅ then 1 else 0) ≤ 1/2 := by
    simpa [P,law] using empty_le_half (base_regular hM) 0
  have hm : P.avg (fun S => (1 - (if S = ∅ then 1 else 0)) * Real.log 2) ≤ P.avg F := by
    apply FiniteLaw.avg_mono
    intro S _
    by_cases h : S = ∅
    · simpa [h] using F_nonneg ∅
    · rw [if_neg h,sub_zero,one_mul]
      exact Real.log_le_log (by norm_num) (two_le_Z h)
  rw [FiniteLaw.avg_mul_const,FiniteLaw.avg_sub,FiniteLaw.avg_const] at hm
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  change _ ≤ P.avg F
  nlinarith

lemma Rates.mean_lower {μ₀ v₀ : ℝ} (h : Rates M μ₀ v₀) (hM : 0 < M) :
    Real.log 2 / 4 ≤ μ₀ := by
  have h' := (mean_two hM).trans (h.mean_le 2)
  norm_num at h'
  linarith

end
end FirstBatch.IV.Grid
