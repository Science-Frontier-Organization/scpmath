import FirstBatch.IV.Discount

/-! # The occupied-grid analogue of Lemma 3.1

We prove a uniform exponential moment of the cut defect. The two interior
discounts are independent of each other and of the crossing box. Hence
exponential moments only require the first-moment identities for the bits.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M l u r : ℕ} {p : Chances Edge} {S : Config} {e : Edge}

def charge (u : ℕ) (e : Edge) (S : Config) :=
  hit e S * (G (S ∩ window e.1 u) * G (S ∩ window u (e.2+1)))

lemma defect_exp_le (u : ℕ) (hs : S ⊆ window l r) :
    Real.exp (cutDefect arc S (2*u)) ≤ 1 + ∑ i ∈ bridge l u r, charge u i S := by
  rw [cut_exp]
  refine add_le_add le_rfl ?_
  have h : ∑ i ∈ bridge l u r, charge u i S =
      ∑ i ∈ crosses arc S (2*u), G (S ∩ window i.1 u) * G (S ∩ window u (i.2+1)) := by
    rw [crosses_eq hs,
      show S ∩ bridge l u r = (bridge l u r).filter (· ∈ S) by ext; simp [and_comm],
      sum_filter]
    simp [charge,hit,ite_mul]
  rw [h]
  exact sum_le_sum fun _ he => weight_le hs he

lemma charge_avg (p : Chances Edge) (he : e ∈ bridge l u r) :
    (bits p (window l r)).avg (charge u e) =
      (p e:ℝ) * (discount p e.1 u * discount p u (e.2+1)) := by
  have he' := mem_bridge.mp he
  have hl : e ∉ window e.1 u := by rw [mem_window]; omega
  have hr : e ∉ window u (e.2+1) := by rw [mem_window]; omega
  have h : window e.1 u ∪ window u (e.2+1) ⊆ (window l r).erase e := by
    apply subset_erase.mpr
    refine ⟨union_subset (window_mono he'.1 ?_) (window_mono ?_ ?_),?_⟩
    · omega
    · omega
    · omega
    · simp [hl,hr]
  unfold charge
  rw [avg_hit_mul p (bridge_subset l u r he)]
  apply congrArg ((p e:ℝ) * ·)
  simp [hl,hr]
  exact avg_bits_independent_of_subset p (window_disjoint le_rfl) h G G

lemma charge_sum_le (hp : Regular M p) (l u r : ℕ) :
    ∑ e ∈ bridge l u r, (bits p (window l r)).avg (charge u e) ≤ 128 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hp.pos
  calc
    _ ≤ ∑ e ∈ bridge l u r,
      (2/(M:ℝ)^2) * (discount p e.1 u * discount p u (e.2+1)) := by
      refine sum_le_sum fun e he => ?_
      rw [charge_avg p he]
      exact mul_le_mul_of_nonneg_right (hp.upper e)
        (mul_nonneg (discount_nonneg _ _ _) (discount_nonneg _ _ _))
    _ = (2/(M:ℝ)^2) *
        ((∑ i ∈ Ico l u, discount p i u) * (∑ j ∈ Ico u r, discount p u (j+1))) := by
      rw [← mul_sum,bridge,sum_product, sum_mul]
      simp only [mul_sum]
    _ ≤ (2/(M:ℝ)^2) * (8*M * (8*M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (left_discount_sum hp l u) (right_discount_sum hp u r)
        (sum_nonneg fun _ _ => discount_nonneg _ _ _) (by positivity)
    _ = _ := by field_simp; ring

/-- Uniform in cut, window, mesh and allowed inhomogeneous intensity. -/
theorem exp_defect (hp : Regular M p) (l u r : ℕ) :
    (bits p (window l r)).avg (fun S => Real.exp (cutDefect arc S (2*u))) ≤ 129 := by
  refine (FiniteLaw.avg_mono _ fun S hS => defect_exp_le u ((bits_atoms p).mp hS)).trans ?_
  rw [FiniteLaw.avg_add,FiniteLaw.avg_const,FiniteLaw.avg_sum _ _ (charge u)]
  linarith [charge_sum_le hp l u r]

lemma pow_le_exp {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    x^a ≤ (a:ℝ)^a * Real.exp x := by
  by_cases ha : a = 0
  · simpa [ha] using Real.one_le_exp hx
  have h : 0 < (a:ℝ) := by positivity
  have h' : x ≤ a * Real.exp (x/a) := by
    rw [mul_comm]
    exact (div_le_iff₀ h).mp (by linarith [Real.add_one_le_exp (x/a)])
  have he : (Real.exp (x/a))^a = Real.exp x := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h.ne']
  simpa only [mul_pow,he] using pow_le_pow_left₀ hx h' a

theorem defect_moment (hp : Regular M p) (l u r a : ℕ) :
    (bits p (window l r)).avg (fun S => (cutDefect arc S (2*u))^a) ≤ (a:ℝ)^a * 129 := by
  refine (FiniteLaw.avg_mono _ fun S _ =>
    pow_le_exp (cutDefect_nonneg arc S (2*u)) a).trans ?_
  rw [FiniteLaw.avg_const_mul]
  exact mul_le_mul_of_nonneg_left (exp_defect hp l u r) (by positivity)

lemma defect_mean_le (hp : Regular M p) (l u r : ℕ) :
    (bits p (window l r)).avg (fun S => cutDefect arc S (2*u)) ≤ 129 := by
  simpa using defect_moment hp l u r 1

end
end FirstBatch.IV.Grid
