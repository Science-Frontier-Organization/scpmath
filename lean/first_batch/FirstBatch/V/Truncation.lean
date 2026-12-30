import FirstBatch.V.RMS

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

variable {t H : ℕ}

theorem below_patience (ht : 0 < t) (hle : t ≤ H) :
    (volume : Measure I).real {u | patience H u < t} = 1 - (√(t:ℝ))⁻¹ := by
  have e : {u | patience H u < t} = {u | t ≤ patience H u}ᶜ := by ext; simp
  rw [e,measureReal_compl (measurableSet_le measurable_const (meas_patience H)),
    survival_prob ht hle]
  simp

theorem last_atom (hh : 0 < H) :
    (volume : Measure I).real {u | patience H u = H} = (√(H:ℝ))⁻¹ := by
  have e : {u | patience H u = H} = {u | H ≤ patience H u} := by
    ext u
    exact ⟨fun h => le_of_eq (Eq.symm h),fun h => le_antisymm (patience_le _ _) h⟩
  rw [e,survival_prob hh le_rfl]

def level (x : Case) (t : ℕ) := if hit x.1 t then outcome x else 0

theorem jump (x : Case) (j : ℕ) :
    level x (j+1) - level x j = if x.1 = j+1 then outcome x else 0 := by
  unfold level hit
  split_ifs <;> first | omega | ring

/-- Identity (7.4) with the actual inclusion probabilities in the denominator. -/
theorem eq74 (H : ℕ) (x : Trial) :
    obs H x = ∑ j ∈ range H,
      if j+1 ≤ patience H x.2 then (level x.1 (j+1)-level x.1 j) /
        (volume : Measure I).real {u | j+1 ≤ patience H u} else 0 := by
  have hle := patience_le H x.2
  by_cases h : hit x.1.1 (patience H x.2)
  · let j := x.1.1 - 1
    have e : x.1.1 = j+1 := by have := h.1; unfold j; omega
    have a : j ∈ range H := mem_range.mpr (by have := h.2; omega)
    rw [sum_eq_single_of_mem j a,obs,if_pos h,jump,if_pos e,
      if_pos (show j+1 ≤ patience H x.2 by rw [←e]; exact h.2),
      survival_prob (by omega) (by omega), ←e,div_inv_eq_mul,mul_comm]
    intro k _ ne
    rw [jump,if_neg (show x.1.1 ≠ k+1 by omega)]
    simp
  · rw [obs,if_neg h]
    symm
    apply sum_eq_zero
    intro j _
    rw [jump]
    unfold hit at h
    split_ifs <;> first | omega | simp

theorem zero_input (H : ℕ) (B : ℝ) (w : Path) (h : ∀ i, outcome (w i).1 = 0) :
    raw H B w = 0 := by
  simp [raw,stopped,avg,spent,obs,h]

theorem zero_variance (P : Measure Case) [IsProbabilityMeasure P]
    (h : ∀ᵐ x ∂P, outcome x = 0) (H : ℕ) (B : ℝ) :
    variance (raw H B) (iid (experiment P)) = 0 := by
  have g : ∀ᵐ w ∂iid (experiment P), ∀ i, outcome (w i).1 = 0 := by
    apply ae_all_iff.mpr
    intro i
    have a : MeasurePreserving Prod.fst (experiment P) P :=
      ⟨measurable_fst,by simp [experiment]⟩
    have g : ∀ᵐ x ∂experiment P, outcome x.1 = 0 :=
      a.quasiMeasurePreserving.ae (p:=fun x => outcome x = 0) h
    exact (coord (experiment P) i).quasiMeasurePreserving.ae
      (p:=fun x => outcome x.1 = 0) g
  have z : raw H B =ᵐ[iid (experiment P)] fun _ => 0 :=
    g.mono (fun w q => zero_input H B w q)
  rw [variance,integral_congr_ae z,integral_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [z] with w h
  simp [h]

/-- The finite projection-bias example in §5.2. -/
theorem projection_bias : (1:ℝ)/4*2 + 3/4*0 = 1/2 ∧
    (1:ℝ)/4*project 2 + 3/4*project 0 = 1/4 := by norm_num [project]

/-- Prefix determinacy of the overflow time and a counterexample for N. -/
def Stopping (X : α → ℝ) (N : (ℕ → α) → ℕ) :=
  ∀ n w v, (∀ i < n, X (w i) = X (v i)) → (N w ≤ n ↔ N v ≤ n)

theorem one_after {X : α → ℝ} {h M : ℝ} (c : Cost X h) (hm : 0 ≤ M) :
    Stopping X (fun w => done X M w+1) := by
  intro n w v e
  have u : spent X n w = spent X n v := sum_congr rfl fun i hi => e i (mem_range.mp hi)
  simp only [Nat.succ_le_iff,← not_le, c.done_ge _ hm,u]

def exampleCost (b : ℕ) : ℝ := if b = 0 then 1 else 2

theorem not_stopping : ¬Stopping exampleCost (done exampleCost 7) := by
  let w : ℕ → ℕ := fun _ => 0
  let v : ℕ → ℕ := fun i => if i = 6 then 1 else 0
  have c : Cost exampleCost 2 := by
    refine ⟨measurable_of_countable _,fun x => ?_,fun x => ?_⟩ <;>
      unfold exampleCost <;> split_ifs <;> norm_num
  have hw : 7 ≤ done exampleCost 7 w := by
    rw [c.done_ge _ (by norm_num)]
    norm_num [w,spent,exampleCost]
  have hv : ¬7 ≤ done exampleCost 7 v := by
    rw [c.done_ge _ (by norm_num)]
    norm_num [spent,Finset.sum_range_succ,v,exampleCost]
  intro h
  have t := h 6 w v (fun i hi => by simp [w,v,show i ≠ 6 by omega])
  omega

#print axioms eq74
#print axioms not_stopping

end
end FirstBatch.V
