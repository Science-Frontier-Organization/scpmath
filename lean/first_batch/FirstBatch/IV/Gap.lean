import FirstBatch.IV.Strip

/-! # A uniform positive expected cost for adding a short interval -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n l r : ℕ} {p : Chances Edge} {e : Edge} {S : Config}

/-- The outside loss equals two cut defects plus the intervening log count. -/
lemma gap_split (hs : S ⊆ window 0 r) (he : e ∈ window 0 r) :
    outsideGap arc S e =
      cutDefect arc S (2*e.1) +
      cutDefect arc (S ∩ window e.1 r) (2*(e.2+1)) +
      F (S ∩ window e.1 (e.2+1)) := by
  have he' := mem_window.mp he
  have hs' : S ∩ window e.1 r ⊆ window e.1 r := inter_subset_right
  rw [outsideGap,show (arc e).lo = 2*e.1 from rfl,left_eq hs e.1,right_endpoint hs he,
    defect_eq hs,defect_eq hs',inter_assoc S (window e.1 r) (window e.1 (e.2+1)),
    inter_eq_right.mpr (window_mono le_rfl (show e.2+1 ≤ r by omega)),
    inter_assoc S (window e.1 r) (window (e.2+1) r),
    inter_eq_right.mpr (window_mono (show e.1 ≤ e.2+1 by omega) le_rfl)]
  unfold F
  ring

lemma mean_short (hp : Regular M p) (h : r ≤ l+2*M) : (bits p (window l r)).avg F ≤ 8 := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hp.pos
  refine (FiniteLaw.avg_mono _ fun S _ => F_le_card S).trans ?_
  rw [avg_card]
  calc
    _ ≤ ∑ _i ∈ window l r, 2/(M:ℝ)^2 := sum_le_sum fun i _ => hp.upper i
    _ ≤ ((2:ℝ)*M)^2 * (2/(M:ℝ)^2) := by
      rw [sum_const,nsmul_eq_mul]
      have hn := (window_card_le l r).trans
        (Nat.pow_le_pow_left (show r-l ≤ 2*M by omega) 2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = _ := by field_simp; ring

lemma gap_mean (hp : Regular M p) (he : e ∈ strip M n) :
    (bits p (window 0 (n*M))).avg (fun S => outsideGap arc S e) ≤ 266 := by
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he
  have he' := mem_window.mp he₁
  have hs : window e.1 (n*M) ⊆ window 0 (n*M) := window_mono (Nat.zero_le _) le_rfl
  have ht : window e.1 (e.2+1) ⊆ window 0 (n*M) := window_mono (Nat.zero_le _) he'.2.2
  refine le_trans (le_of_eq (FiniteLaw.avg_congr _ fun S hS =>
      gap_split ((bits_atoms p).mp hS) he₁)) ?_
  rw [FiniteLaw.avg_add,FiniteLaw.avg_add,
    avg_bits_restrict p hs (fun S => cutDefect arc S (2*(e.2+1))),
    avg_bits_restrict p ht F]
  linarith [defect_mean_le hp 0 e.1 (n*M),defect_mean_le hp e.1 (e.2+1) (n*M),
    mean_short hp he₂]

lemma gap_erase (S : Config) (e : Edge) :
    outsideGap arc (S.erase e) e ≤ outsideGap arc S e := by
  have h₁ : leftOf arc (S.erase e) (arc e).lo = leftOf arc S (arc e).lo := by
    ext i
    by_cases h : i = e
    · simp [leftOf,h,not_le_of_gt (arc e).proper]
    · simp [leftOf,h]
  have h₂ : rightOf arc (S.erase e) (arc e).hi = rightOf arc S (arc e).hi := by
    ext i
    by_cases h : i = e
    · simp [rightOf,h,not_le_of_gt (arc e).proper]
    · simp [rightOf,h]
  rw [outsideGap,outsideGap,h₁,h₂]
  exact sub_le_sub (sub_le_sub (logPacks_mono _ (erase_subset _ _)) le_rfl) le_rfl

lemma gap_without (hp : Regular M p) (he : e ∈ strip M n) :
    (bits p ((window 0 (n*M)).erase e)).avg (fun S => outsideGap arc S e) ≤ 266 := by
  rw [← avg_bits_restrict p (erase_subset e (window 0 (n*M)))]
  refine le_trans ?_ (gap_mean hp he)
  apply FiniteLaw.avg_mono
  intro S hS
  have h : S ∩ (window 0 (n*M)).erase e = S.erase e := by
    ext i
    simp only [mem_inter,mem_erase]
    have ht := (bits_atoms p).mp hS
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,ht h.2⟩⟩
  rw [h]
  exact gap_erase S e

def gain : ℝ := Real.log (1 + Real.exp (-532)) / 2

lemma gain_pos : 0 < gain := by
  unfold gain
  exact div_pos (Real.log_pos (by linarith [Real.exp_pos (-532)])) (by norm_num)

lemma gain_lt_one : gain < 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-532) by positivity)
  unfold gain
  linarith [Real.exp_le_one_iff.mpr (show (-532:ℝ) ≤ 0 by norm_num)]

lemma gain_pointwise (he : e ∉ S) :
    (1 - outsideGap arc S e / 532) * (2*gain) ≤ F (insert e S) - F S := by
  unfold F
  rw [add_one_log arc S he]
  by_cases h : outsideGap arc S e ≤ 532
  · refine le_trans (mul_le_of_le_one_left (by linarith [gain_pos])
      (by linarith [outsideGap_nonneg arc S e])) ?_
    rw [show 2*gain = Real.log (1 + Real.exp (-532)) by unfold gain; ring]
    exact Real.log_le_log (by positivity) (by gcongr)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [gain_pos])).trans
      (Real.log_nonneg (by linarith [Real.exp_pos (-outsideGap arc S e)]))

theorem influence_short (hp : Regular M p) (he : e ∈ strip M n) :
    gain ≤ influence p (window 0 (n*M)) F e := by
  unfold influence
  refine le_trans ?_ (FiniteLaw.avg_mono _ fun S hS => gain_pointwise (e := e) (S := S)
    fun h => not_mem_erase e _ ((bits_atoms p).mp hS h))
  rw [FiniteLaw.avg_mul_const,FiniteLaw.avg_sub,FiniteLaw.avg_const,FiniteLaw.avg_div]
  nlinarith [gap_without hp he,gain_pos]

end
end FirstBatch.IV.Grid
