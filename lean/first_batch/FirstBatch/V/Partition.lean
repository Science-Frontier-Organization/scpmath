import FirstBatch.V.Budget

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ} {i j n : ℕ}

abbrev slice (X : α → ℝ) (M : ℝ) (n : ℕ) :=
  (iid μ).restrict {w | done X M w = n}

/-- Exchangeability on {N=n}. No conditioning on a positive-probability event. -/
theorem transpose (c : Cost X h) (hm : 0 ≤ M) (hi : i < n) (hj : j < n)
    (f : (ℕ → α) → ℝ) :
    ∫ w, f (swap i j w) ∂slice μ X M n = ∫ w, f w ∂slice μ X M n := by
  let A := {w | done X M w = n}
  rw [slice, ← integral_indicator (c.event hm n), ← integral_indicator (c.event hm n)]
  refine Eq.trans ?_ (swap_mean μ i j (A.indicator f))
  congr 1
  funext w
  simp only [A, Set.indicator, Set.mem_setOf_eq, c.swap_event w hm hi hj]

theorem partition (c : Cost X h) (hm : 0 ≤ M) {l : ℕ} (hl : ∀ w, l ≤ done X M w)
    (f : ℕ → (ℕ → α) → ℝ) (hf : ∀ n, Integrable (f n) (iid μ)) :
    Integrable (fun w => f (done X M w) w) (iid μ) ∧
    (∫ w, f (done X M w) w ∂iid μ) =
      ∑ n ∈ Icc l ⌊M⌋₊, ∫ w, f n w ∂slice μ X M n := by
  let F (n : ℕ) := {w | done X M w = n}.indicator (f n)
  have fi (n) : Integrable (F n) (iid μ) := (hf n).indicator (c.event hm n)
  have e : (fun w => f (done X M w) w) = fun w => ∑ n ∈ Icc l ⌊M⌋₊, F n w := by
    funext w
    rw [sum_eq_single_of_mem (done X M w) (mem_Icc.mpr ⟨hl w,c.done_le w hm⟩)]
    · simp [F,Set.indicator]
    · intro b _ hb
      simp [F,Set.indicator,hb.symm]
  rw [e,integral_finset_sum _ (fun i _ => fi i)]
  refine ⟨integrable_finset_sum _ (fun i _ => fi i), sum_congr rfl fun n _ => ?_⟩
  exact integral_indicator (c.event hm n)

theorem total (c : Cost X h) (hm : 0 ≤ M) {l : ℕ} (hl : ∀ w, l ≤ done X M w)
    {f : (ℕ → α) → ℝ} (hf : Integrable f (iid μ)) :
    (∫ w, f w ∂iid μ) = ∑ n ∈ Icc l ⌊M⌋₊, ∫ w, f w ∂slice μ X M n :=
  (partition μ c hm hl (fun _ => f) (fun _ => hf)).2

theorem spent_int {Z : α → ℝ} (hz : Integrable Z μ) (n : ℕ) :
    Integrable (spent Z n) (iid μ) :=
  integrable_finset_sum _ (fun i _ => coord_int μ hz i)

theorem spent_mean {Z : α → ℝ} (hz : Integrable Z μ) (mz : Measurable Z) (n : ℕ) :
    ∫ w, spent Z n w ∂iid μ = n * ∫ z, Z z ∂μ := by
  unfold spent
  rw [integral_finset_sum _ (fun i _ => coord_int μ hz i)]
  simp [coord_mean μ mz]

theorem avg_int {Z : α → ℝ} (hz : Integrable Z μ) (n : ℕ) :
    Integrable (avg Z n) (iid μ) := (spent_int μ hz n).div_const _

theorem avg_lp (hz : MemLp Z 2 μ) (n : ℕ) : MemLp (avg Z n) 2 (iid μ) := by
  have p : MemLp (spent Z n) 2 (iid μ) := by
    induction n with
    | zero => simp [show spent Z 0 = 0 from funext (spent_zero Z)]
    | succ n ih =>
      have e : spent Z (n+1) = spent Z n + fun w => Z (w n) := funext (spent_succ Z n)
      rw [e]
      exact ih.add (coord_lp μ hz n)
  unfold avg
  simpa [div_eq_mul_inv,mul_comm,Pi.smul_def] using p.const_smul (n:ℝ)⁻¹

theorem one_lower (c : Cost X h) (hm : 0 ≤ M) (hh : h ≤ M) (w : ℕ → α) :
    1 ≤ done X M w := (c.done_ge w hm 1).mpr ((c.bounds w 1).2.trans (by simpa))

theorem two_lower (c : Cost X h) (hm : 0 ≤ M) (hh : 2*h ≤ M) (w : ℕ → α) :
    2 ≤ done X M w := (c.done_ge w hm 2).mpr ((c.bounds w 2).2.trans (by simpa))

end
end FirstBatch.V
