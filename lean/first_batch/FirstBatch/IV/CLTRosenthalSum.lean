import FirstBatch.IV.CLTRosenthalIncrement

/-! # IV Appendix A.2. Summing the independent increments -/

namespace FirstBatch.IV.Rosenthal
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {H : ι → Ω → ℝ} {m k j : ℕ}

def addends (H : ι → Ω → ℝ) (s : Finset ι) : Ω → ℝ := fun ω => ∑ i ∈ s, H i ω

def squares (P : Measure Ω) (H : ι → Ω → ℝ) (s : Finset ι) :=
  ∑ i ∈ s, ∫ ω, H i ω ^ 2 ∂P

def moments (P : Measure Ω) (k : ℕ) (H : ι → Ω → ℝ) (s : Finset ι) :=
  ∑ i ∈ s, moment P k (H i)

omit [IsProbabilityMeasure P] in
lemma squares_nonneg (P : Measure Ω) (H : ι → Ω → ℝ) (s : Finset ι) :
    0 ≤ squares P H s :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure P] in
lemma moments_nonneg (P : Measure Ω) (k : ℕ) (H : ι → Ω → ℝ) (s : Finset ι) :
    0 ≤ moments P k H s :=
  sum_nonneg fun _ _ => moment_nonneg ..

lemma accumulate (s : Finset ι) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun H P) (hz : ∀ i ∈ s, ∫ ω, H i ω ∂P = 0)
    (hp : ∀ i ∈ s, MemLp (H i) ((m+2:ℕ):ℝ≥0∞) P)
    {M : ℝ} (hm : ∀ t ⊆ s, moment P m (addends H t) ≤ M) :
    ∀ t ⊆ s, moment P (m+2) (addends H t) ≤
      stepConst m * (M * squares P H t + moments P (m+2) H t) := by
  intro t
  induction t using Finset.induction_on with
  | empty => simp [moment,addends,squares,moments]
  | @insert i t hn ih =>
    intro hst
    have ht : t ⊆ s := (Finset.subset_insert ..).trans hst
    have hs : i ∈ s := hst (Finset.mem_insert_self ..)
    have h₁ : IndepFun (addends H t) (H i) P := by
      have eq : addends H t = ∑ j ∈ t, H j := by funext ω; simp [addends]
      rw [eq]
      exact hi.indepFun_finset_sum_of_not_mem mh hn
    have h₂ : MemLp (addends H t) ((m+2:ℕ):ℝ≥0∞) P :=
      memLp_finset_sum _ (fun j hj => hp j (ht hj))
    have he : addends H (insert i t) = fun ω => addends H t ω + H i ω := by
      funext ω
      rw [addends,sum_insert hn,add_comm];rfl
    rw [he]
    refine (increment h₂ (hp i hs) h₁ (hz i hs)).trans ?_
    have h₃ := mul_le_mul_of_nonneg_right (hm t ht)
      (show 0 ≤ ∫ ω, H i ω ^ 2 ∂P from integral_nonneg fun _ => sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₃ (le_refl (moment P (m+2) (H i))))
      (step_nonneg m)
    refine (add_le_add (ih ht) h₄).trans_eq ?_
    unfold squares moments
    rw [sum_insert hn,sum_insert hn]; ring

lemma common_bound (s : Finset ι) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun H P) (hz : ∀ i ∈ s, ∫ ω, H i ω ∂P = 0)
    (hp : ∀ i ∈ s, MemLp (H i) ((m+2:ℕ):ℝ≥0∞) P) :
    ∃ u ⊆ s, ∀ t ⊆ s, moment P (m+2) (addends H t) ≤
      stepConst m * (moment P m (addends H u) * squares P H s + moments P (m+2) H s) := by
  obtain ⟨u,hu,hm⟩ := s.powerset.exists_max_image
    (fun v => moment P m (addends H v)) (powerset_nonempty s)
  refine ⟨u,mem_powerset.mp hu,?_⟩
  intro t ht
  refine (accumulate s mh hi hz hp (fun v hv => hm v (mem_powerset.mpr hv)) t ht).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (step_nonneg m)
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))
      (moment_nonneg ..)
  · exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => moment_nonneg ..)

end
end FirstBatch.IV.Rosenthal
