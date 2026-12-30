import FirstBatch.V.Test
import FirstBatch.V.Stopped

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

/-! First-step decomposition of the random stopping rule. -/
def prepend (x : α) (w : ℕ → α) : ℕ → α
  | 0 => x
  | k+1 => w k

theorem meas_prepend : Measurable (fun p : α × (ℕ → α) => prepend p.1 p.2) := by
  apply measurable_pi_lambda
  rintro (_|k)
  · exact measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem prepend_law : MeasurePreserving (fun p : α × (ℕ → α) => prepend p.1 p.2)
    (μ.prod (iid μ)) (iid μ) := by
  refine ⟨meas_prepend,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply meas_prepend (MeasurableSet.pi s.countable_toSet ht)]
  let r := s.preimage Nat.succ Nat.succ_injective.injOn
  have e : (fun p : α × (ℕ → α) => prepend p.1 p.2) ⁻¹' Set.pi (↑s) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (↑r) (fun k => t (k+1)) := by
    ext p
    constructor
    · intro h
      change ∀ j ∈ s, prepend p.1 p.2 j ∈ t j at h
      constructor
      · split_ifs with q
        · exact h 0 q
        · exact Set.mem_univ _
      · exact fun j hj => h (j+1) ((mem_preimage (f:=Nat.succ)).mp hj)
    · rintro ⟨a,b⟩ (_|j) hj
      · simpa only [if_pos (show 0 ∈ s from hj)] using a
      · exact b j ((mem_preimage (f:=Nat.succ)).mpr hj)
  have q : ∏ i ∈ r, μ (t (i+1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    refine prod_bij (fun i _ => i+1) (fun i hi =>
      mem_erase.mpr ⟨Nat.succ_ne_zero _,(mem_preimage (f:=Nat.succ)).mp hi⟩)
      (fun _ _ _ _ e => Nat.succ.inj e) ?_ (fun _ _ => rfl)
    rintro (_|j) hj
    · exact ((mem_erase.mp hj).1 rfl).elim
    · exact ⟨j,(mem_preimage (f:=Nat.succ)).mpr (mem_erase.mp hj).2,rfl⟩
  rw [e,Measure.prod_prod,iid,Measure.infinitePi_pi _ (fun _ h => ht _ ((mem_preimage (f:=Nat.succ)).mp h)),q]
  split_ifs with h
  · rw [mul_comm]; exact prod_erase_mul s _ h
  · rw [measure_univ,one_mul,erase_eq_of_not_mem h]

theorem peel {f : (ℕ → α) → ℝ} (mf : Measurable f) (h : Integrable f (iid μ)) :
    (∫ w, f w ∂iid μ) = ∫ x, ∫ w, f (prepend x w) ∂iid μ ∂μ := by
  have e := prepend_law μ
  exact (pull e mf).symm.trans
    (integral_prod _ ((e.integrable_comp h.aestronglyMeasurable).mpr h))

omit [MeasurableSpace α] in
theorem spent_prepend (X : α → ℝ) (x : α) (w : ℕ → α) (n : ℕ) :
    spent X (n+1) (prepend x w) = spent X n w + X x := by
  rw [spent,sum_range_succ']; rfl

variable {X : α → ℝ} {h b : ℝ}

theorem done_prepend (c : Cost X h) (x : α) (w : ℕ → α) (hb : 0 ≤ b) :
    done X b (prepend x w) = if X x ≤ b then done X (b-X x) w+1 else 0 := by
  split_ifs with e
  · rw [c.done_eq _ hb,spent_prepend,spent_prepend]
    have g := Cost.fits (X:=X) w (sub_nonneg.mpr e)
    have v := c.over w (b-X x)
    constructor <;> linarith
  · rw [c.done_eq _ hb,spent_prepend]
    simp only [spent_zero,zero_add]
    exact ⟨hb,lt_of_not_ge e⟩

def reciprocal (X : α → ℝ) (b : ℝ) (n : ℕ) (w : ℕ → α) :=
  1 / ((n:ℝ) + done X b w)

theorem test_reciprocal (c : Cost X h) (hb : 0 ≤ b) (n : ℕ) (hn : 0 < n) :
    Test (reciprocal X b n) := by
  have m : Measurable (fun w => (done X b w:ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (c.meas_done hb)
  refine ⟨measurable_const.div (measurable_const.add m),1,fun w => ?_⟩
  have t : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  rw [reciprocal,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) (done X b w)]

theorem reciprocal_step (c : Cost X h) (hb : 0 ≤ b) (n : ℕ) (x : α) (w : ℕ → α) :
    reciprocal X b n (prepend x w) =
    if X x ≤ b then reciprocal X (b-X x) (n+1) w else 1/n := by
  simp only [reciprocal,done_prepend c x w hb]
  split_ifs
  · push_cast; ring
  · simp

/-- The count law from the difference of two consecutive renewal tails. -/
theorem renewal_mass (c : Cost X h) (hb : 0 ≤ b) (n : ℕ) :
    (iid μ).real {w | done X b w = n} =
      (iid μ).real {w | spent X n w ≤ b} - (iid μ).real {w | spent X (n+1) w ≤ b} := by
  have e : {w | done X b w = n} =
      {w | spent X n w ≤ b} \ {w | spent X (n+1) w ≤ b} := by
    ext w
    simp [c.done_eq w hb,not_le]
  rw [e]
  exact measureReal_diff (fun w hw => (c.mono w (Nat.le_succ n)).trans hw)
    (measurableSet_le (meas_spent c.meas _) measurable_const)

end Audit

end
end FirstBatch.V
