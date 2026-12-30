import FirstBatch.IV.PPPMatch
import FirstBatch.IV.Sampling

/-! # Exact pointer and discrepancy marginals of the enlarged sample -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal
noncomputable section

variable {b n i : ℕ} {R : ℝ}

lemma projection_law {κ : Type*} {X : κ → Type*} [∀ j, MeasurableSpace (X j)]
    (d : Source → Batch) (s : κ → Source) (hs : Function.Injective s)
    (f : ∀ j, Draw → X j) (mf : ∀ j, Measurable (f j))
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (h : ∀ j, (d (s j)).law.map (f j) = μ j) :
    MeasurePreserving (fun ω : Sample => fun j => f j (ω (s j))) (family d)
      (Measure.infinitePi μ) := by
  let g := fun j (ω : Sample) => f j (ω (s j))
  have mg (j) : Measurable (g j) := (mf j).comp (measurable_pi_apply _)
  have m : Measurable (fun ω j => g j ω) := measurable_pi_lambda _ mg
  have h₁ : iIndepFun g (family d) :=
    (iIndepFun.precomp hs (family_indep d)).comp f mf
  refine ⟨m,Measure.eq_infinitePi μ ?_⟩
  intro t u hu
  have h₂ : Set.pi (↑t) u = ⋂ j ∈ t, (fun y : ∀ j, X j => y j) ⁻¹' (u j) := by
    ext y
    simp [Set.pi]
  have ht : MeasurableSet (Set.pi (↑t) u) := by
    rw [h₂]
    exact Finset.measurableSet_biInter t fun j hj => measurable_pi_apply j (hu j hj)
  change (family d).map (fun ω j => g j ω) _ = _
  rw [Measure.map_apply m ht,h₂]
  simp only [Set.preimage_iInter,Set.preimage_preimage]
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h₁ t hu).trans ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [← Measure.map_apply (mg j) (hu j hj)]
  change (family d).map (f j ∘ fun ω => ω (s j)) _ = _
  rw [← Measure.map_map (mf j) (measurable_pi_apply _),family_proj,h]

def takeTrial (ω : Sample) : Discrepancy.Sample Discrepancy.Index :=
  fun i => (ω (.inl i)).1

theorem takeTrial_law (b : ℕ) (R : ℝ) :
    MeasurePreserving takeTrial (prob b R) (law (rates b R)) := by
  refine projection_law (data b R) Sum.inl Sum.inl_injective
    (fun _ => Prod.fst) (fun _ => measurable_fst) (fun i => trial (rates b R i)) ?_
  intro i
  rw [Batch.map_first,data_inl]
  rfl

theorem lemma53_matched (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    MemLp (T₁ b n ∘ takeTrial) (ENNReal.ofReal p) (prob b (cutoff n)) ∧
    eLpNorm (T₁ b n ∘ takeTrial) (ENNReal.ofReal p) (prob b (cutoff n)) ≤
      ENNReal.ofReal (normConst ⌈p⌉₊ * (1 + Real.log ((n:ℝ)+2)) ^ 5) := by
  obtain ⟨hm,he⟩ := lemma53 hb hp n
  have h := takeTrial_law b (cutoff n)
  exact ⟨hm.comp_measurePreserving h,
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable h).trans_le he⟩

lemma pointer_valid (hb : 0 < b) (hi : 0 < i) (R : ℝ) :
    ∀ᵐ x ∂(slot b i R).law, pointer b x < i := by
  have hz : ∀ᵐ x ∂(slot b i R).law, ∀ k, i ≤ k → pointer b x ≠ k := by
    rw [ae_all_iff]
    intro k
    by_cases h : i ≤ k
    · simp only [h,true_implies]
      rw [ae_iff,← measureReal_eq_zero_iff]
      simpa only [not_not,if_neg (not_lt_of_ge h)] using slot_pointer hb hi R k
    · simp [h]
  filter_upwards [hz] with x hx
  exact lt_of_not_ge (fun h => hx _ h rfl)

def index {b : ℕ} (p : ℕ × Fin b) : Source := .inl (p.1+1,p.2.val+1)

lemma index_injective (b : ℕ) : Function.Injective (index (b := b)) := by
  intro i j h
  simp only [index,Sum.inl.injEq,Prod.mk.injEq,Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 (Fin.ext h.2)

def select (p : ℕ × Fin b) (x : Draw) : Fin (p.1+1) :=
  if hp : pointer b x < p.1+1 then ⟨pointer b x,hp⟩ else 0

lemma select_measurable (p : ℕ × Fin b) : Measurable (select p) := by
  let f : ℕ → Fin (p.1+1) := fun n => if h : n < p.1+1 then ⟨n,h⟩ else 0
  exact (measurable_of_countable f).comp (pointer_measurable _)

lemma select_law (hb : 0 < b) (R : ℝ) (p : ℕ × Fin b) :
    ((data b R (index p)).law).map (select p) = slotMeasure p := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (select_measurable p) (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have he : (slot b (p.1+1) R).law.real (select p ⁻¹' {k}) =
      (slot b (p.1+1) R).law.real {x | pointer b x = k.val} := by
    apply measureReal_congr
    filter_upwards [pointer_valid hb (Nat.succ_pos p.1) R] with x hx
    apply propext
    change select p x = k ↔ pointer b x = k.val
    simp [select,hx,Fin.ext_iff]
  have h := pointer_uniform p k
  change pointerLaw b {ω | ω p ∈ ({k} : Set _)} = _ at h
  rw [pointer_projection] at h
  change (slot b (p.1+1) R).law.real (select p ⁻¹' {k}) = _
  rw [he,slot_pointer hb (Nat.succ_pos _) R _,if_pos k.isLt,h,ENNReal.toReal_inv,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

def pointers (b : ℕ) (ω : Sample) : FirstBatch.IV.Sample b :=
  fun p => select p (ω (index p))

/-- The very same enlarged probability space realizes the entire original
countably infinite pointer history. -/
theorem pointers_law (hb : 0 < b) (R : ℝ) :
    MeasurePreserving (pointers b) (prob b R) (pointerLaw b) :=
  projection_law _ _ (index_injective b) select select_measurable slotMeasure (select_law hb R)

end
end FirstBatch.IV.Poisson.Marked
