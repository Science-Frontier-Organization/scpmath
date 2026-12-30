import FirstBatch.V.AuditRenewal

/-! # Appendix B. The four accumulators in the renewal computation

The row indexed by n stores the probability of N=n and three unnormalised
moments on this event, as in exact_run. Its update is valid for a general
i.i.d. law and does not require independence of cost and reward.
-/

namespace FirstBatch.V.Audit.Renewal
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

structure Row where
  p : ℝ
  s : ℝ
  ss : ℝ
  u : ℝ

def Row.empty : Row := ⟨0,0,0,0⟩
def Row.extend (r : Row) (z : ℝ) : Row :=
  ⟨r.p, r.s + z * r.p, r.ss + 2*z*r.s + z^2*r.p, r.u + z^2*r.p⟩

def table (X Z : α → ℝ) (b : ℝ) (n : ℕ) : Row :=
  let m := slice μ X b n
  ⟨∫ _, (1:ℝ) ∂m, ∫ w, spent Z n w ∂m, ∫ w, spent Z n w ^ 2 ∂m,
    ∫ w, spent (fun x => Z x ^ 2) n w ∂m⟩

def combineRows (f : α → Row) : Row :=
  ⟨∫ x, (f x).p ∂μ, ∫ x, (f x).s ∂μ, ∫ x, (f x).ss ∂μ, ∫ x, (f x).u ∂μ⟩

variable {X Z : α → ℝ} {h b : ℝ}

lemma table_probability (X Z : α → ℝ) (b : ℝ) (n : ℕ) :
    (table μ X Z b n).p = (iid μ).real {w | done X b w = n} := by
  simp [table,slice,Measure.real]

theorem table_zero (c : Cost X h) (hb : 0 ≤ b) (Z : α → ℝ) :
    table μ X Z b 0 = ⟨μ.real {x | b < X x},0,0,0⟩ := by
  have e : {w | done X b w = 0} = {w | b < X (w 0)} := by
    ext w
    rw [Set.mem_setOf,c.done_eq w hb 0,spent_succ,spent_zero,zero_add,and_iff_right hb]
    rfl
  have p : (iid μ).real {w | b < X (w 0)} = μ.real {x | b < X x} :=
    push_prob (coord μ 0) (s := {x | b < X x}) (measurableSet_lt measurable_const c.meas)
  have h₀ := table_probability μ X Z b 0
  rw [e,p] at h₀
  dsimp only [table] at h₀ ⊢
  simp [h₀]

theorem peel_next (c : Cost X h) (hb : 0 ≤ b) (n : ℕ) {f : (ℕ → α) → ℝ}
    (mf : Measurable f) (hf : Integrable f (iid μ)) :
    (∫ w, f w ∂slice μ X b (n+1)) =
      ∫ x, if X x ≤ b then (∫ w, f (prepend x w) ∂slice μ X (b-X x) n) else 0 ∂μ := by
  have hn := c.event hb (n+1)
  rw [slice,←integral_indicator hn,peel μ (mf.indicator hn) (hf.indicator hn)]
  congr 1
  funext x
  by_cases hx : X x ≤ b
  · rw [if_pos hx,slice,←integral_indicator (c.event (sub_nonneg.mpr hx) n)]
    simp [Set.indicator,done_prepend c _ _ hb,hx]
  · simp [Set.indicator,done_prepend c _ _ hb,hx]

lemma spent_lp (hz : MemLp Z 2 μ) (n : ℕ) : MemLp (spent Z n) 2 (iid μ) := by
  induction n with
  | zero => simp [show spent Z 0 = 0 from funext (spent_zero Z)]
  | succ n ih =>
    have e : spent Z (n+1) = spent Z n + fun w => Z (w n) := funext (spent_succ Z n)
    rw [e]
    exact ih.add (coord_lp μ hz n)

theorem table_step (c : Cost X h) (hb : 0 ≤ b) (mz : Measurable Z) (hz : MemLp Z 2 μ)
    (n : ℕ) :
    table μ X Z b (n+1) = combineRows μ (fun x =>
      if X x ≤ b then (table μ X Z (b-X x) n).extend (Z x) else Row.empty) := by
  have ms : Measurable (fun x => Z x ^ 2) := mz.pow_const _
  have zi := hz.integrable one_le_two
  dsimp only [combineRows,table]
  congr 1
  · rw [peel_next μ c hb n measurable_const (integrable_const _)]
    congr 1
    funext x
    split_ifs <;> rfl
  · rw [peel_next μ c hb n (meas_spent mz _) (spent_int μ zi _)]
    congr 1
    funext x
    split_ifs with hx
    · simp only [spent_prepend,Row.extend]
      rw [integral_add (spent_int μ zi n).restrict (integrable_const _)]
      simp [integral_const,mul_comm]
    · rfl
  · rw [peel_next μ c hb n ((meas_spent mz _).pow_const _) (spent_lp μ hz _).integrable_sq]
    congr 1
    funext x
    split_ifs with hx
    · simp only [spent_prepend,Row.extend]
      have e (w : ℕ → α) : (spent Z n w + Z x)^2 =
          spent Z n w ^ 2 + (2 * Z x) * spent Z n w + Z x ^ 2 := by ring
      simp only [e]
      have i := (spent_lp μ hz n).integrable_sq
      have j := (spent_int μ zi n).const_mul (2 * Z x)
      erw [integral_add (i.add j).restrict (integrable_const _),
        integral_add i.restrict j.restrict,integral_const_mul]
      simp [integral_const,mul_comm]
    · rfl
  · rw [peel_next μ c hb n (meas_spent ms _) (spent_int μ hz.integrable_sq _)]
    congr 1
    funext x
    split_ifs with hx
    · simp only [spent_prepend,Row.extend]
      rw [integral_add (spent_int μ hz.integrable_sq n).restrict (integrable_const _)]
      simp [integral_const,mul_comm]
    · rfl

theorem normalized (c : Cost X h) (hb : 0 ≤ b) (Z : α → ℝ) :
    (∑ n ∈ Icc 0 ⌊b⌋₊, (table μ X Z b n).p) = 1 := by
  have ht := total μ c hb (fun _ => Nat.zero_le _) (integrable_const (1:ℝ))
  simpa [table] using ht.symm

theorem table_mean (c : Cost X h) (hm : h ≤ b) (mz : Measurable Z) (hz : Integrable Z μ) :
    (∑ n ∈ Icc 1 ⌊b⌋₊, (table μ X Z b n).s / n) = ∫ x, Z x ∂μ := by
  have hb : 0 ≤ b := by linarith [c.height μ]
  refine Eq.trans ?_ (unbiased μ c hb hm mz hz).2
  refine Eq.trans ?_ (partition μ c hb (one_lower c hb hm) (avg Z) (avg_int μ hz)).2.symm
  simp only [table,avg,integral_div]

end
end FirstBatch.V.Audit.Renewal
