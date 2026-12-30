import FirstBatch.V.Partition

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ} {i j n : ℕ}

theorem slice_mean (c : Cost X h) (hm : 0 ≤ M) (hn : 0 < n) (hz : Integrable Z μ) :
    ∫ w, avg Z n w ∂slice μ X M n = ∫ w, Z (w 0) ∂slice μ X M n := by
  unfold avg spent
  rw [integral_div,integral_finset_sum _ (fun i _ => (coord_int μ hz i).restrict)]
  have ts (i : ℕ) (hi : i ∈ range n) :
      ∫ w, Z (w i) ∂slice μ X M n = ∫ w, Z (w 0) ∂slice μ X M n := by
    simpa [swap] using transpose μ c hm hn (mem_range.mp hi) (fun w => Z (w 0))
  erw [sum_congr rfl ts,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem unbiased (c : Cost X h) (hm : 0 ≤ M) (hh : h ≤ M)
    (mz : Measurable Z) (hz : Integrable Z μ) :
    Integrable (stopped X Z M) (iid μ) ∧
    (∫ w, stopped X Z M w ∂iid μ) = ∫ x, Z x ∂μ := by
  have p := partition μ c hm (one_lower c hm hh) (avg Z) (avg_int μ hz)
  refine ⟨p.1,p.2.trans ?_⟩
  rw [← coord_mean μ mz 0, total μ c hm (one_lower c hm hh) (coord_int μ hz 0)]
  exact sum_congr rfl fun n hn => slice_mean μ c hm (mem_Icc.mp hn).1 hz

theorem prod_int (hz : MemLp Z 2 μ) (i j : ℕ) :
    Integrable (fun w : ℕ → α => Z (w i) * Z (w j)) (iid μ) :=
  (coord_lp μ hz i).integrable_mul (coord_lp μ hz j)

theorem slice_sq_first (c : Cost X h) (hm : 0 ≤ M) (hn : 0 < n) (hz : MemLp Z 2 μ) :
    ∫ w, avg Z n w ^ 2 ∂slice μ X M n =
      ∫ w, Z (w 0) * avg Z n w ∂slice μ X M n := by
  have e : (fun w => avg Z n w ^ 2) =
      fun w => (∑ i ∈ range n, Z (w i) * avg Z n w) / n := by
    funext w
    rw [← sum_mul,pow_two]
    unfold avg spent
    ring
  erw [e,integral_div,integral_finset_sum _ (fun i _ =>
    ((coord_lp μ hz i).integrable_mul (avg_lp μ hz n)).restrict)]
  have ts (i : ℕ) (hi : i ∈ range n) :
      ∫ w, Z (w i) * avg Z n w ∂slice μ X M n =
        ∫ w, Z (w 0) * avg Z n w ∂slice μ X M n := by
    have hi' := mem_range.mp hi
    have e' (w : ℕ → α) : avg Z n (swap 0 i w) = avg Z n w := by
      simp only [avg,spent,swap_sum hn hi']
    simpa only [e', show ∀ w : ℕ → α, swap 0 i w 0 = w i by simp [swap]] using
      transpose μ c hm hn hi' (fun w => Z (w 0) * avg Z n w)
  erw [sum_congr rfl ts,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

def diff (Z : α → ℝ) (w : ℕ → α) := (Z (w 0) - Z (w 1)) ^ 2 / 2

theorem diff_int (hz : MemLp Z 2 μ) : Integrable (diff Z) (iid μ) :=
  ((coord_lp μ hz 0).sub (coord_lp μ hz 1)).integrable_sq.div_const _

theorem diff_mean (c : Cost X h) (hm : 0 ≤ M) (hn : 1 < n) (hz : MemLp Z 2 μ) :
    ∫ w, diff Z w ∂slice μ X M n = (∫ w, Z (w 0) ^ 2 ∂slice μ X M n) -
      ∫ w, Z (w 0) * Z (w 1) ∂slice μ X M n := by
  have ts : (∫ w, Z (w 1) ^ 2 ∂slice μ X M n) =
      ∫ w, Z (w 0) ^ 2 ∂slice μ X M n := by
    simpa [swap] using transpose μ c hm (show 0 < n by omega) hn (fun w => Z (w 0) ^ 2)
  have e : diff Z = fun w => (Z (w 0)^2 + Z (w 1)^2)/2 - Z (w 0) * Z (w 1) := by
    funext w
    unfold diff
    ring
  have a := (coord_lp μ hz 0).integrable_sq
  have b := (coord_lp μ hz 1).integrable_sq
  erw [e,integral_sub ((a.add b).div_const 2).restrict (prod_int μ hz 0 1).restrict,
    integral_div,integral_add a.restrict b.restrict,ts]
  ring

/-- The diagonal and off-diagonal terms of (5.7), integrated on {N=n}. -/
theorem slice_second (c : Cost X h) (hm : 0 ≤ M) (hn : 1 < n) (hz : MemLp Z 2 μ) :
    ∫ w, avg Z n w ^ 2 ∂slice μ X M n =
      (∫ w, Z (w 0) * Z (w 1) ∂slice μ X M n) + ∫ w, diff Z w / n ∂slice μ X M n := by
  have hn' : 0 < n := by omega
  let A := ∫ w, Z (w 0) ^ 2 ∂slice μ X M n
  let B := ∫ w, Z (w 0) * Z (w 1) ∂slice μ X M n
  have z : 0 ∈ range n := mem_range.mpr hn'
  have ts (i : ℕ) (hi : i ∈ range n) :
      (∫ w, Z (w 0) * Z (w i) ∂slice μ X M n) =
        B + (if i = 0 then (A-B) else 0) := by
    split_ifs with hi0
    · subst i
      simp [B,A,pow_two]
    · have h0 : ∀ w : ℕ → α, swap 1 i w 0 = w 0 := by
        simp [swap,Equiv.swap_apply_def,Ne.symm hi0]
      have h1 : ∀ w : ℕ → α, swap 1 i w 1 = w i := by simp [swap]
      simpa only [h0,h1,add_zero,B] using
        transpose μ c hm hn (mem_range.mp hi) (fun w => Z (w 0) * Z (w 1))
  have e : (fun w => Z (w 0) * avg Z n w) =
      fun w => (∑ i ∈ range n, Z (w 0) * Z (w i)) / n := by
    funext w
    rw [← mul_sum,avg,spent,mul_div_assoc]
  rw [slice_sq_first μ c hm hn' hz,e,integral_div,integral_finset_sum _
    (fun i _ => (prod_int μ hz 0 i).restrict),sum_congr rfl ts,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,sum_ite_eq',if_pos z,integral_div,diff_mean μ c hm hn hz]
  change (n*B+(A-B))/n = B+(A-B)/n
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

end
end FirstBatch.V
