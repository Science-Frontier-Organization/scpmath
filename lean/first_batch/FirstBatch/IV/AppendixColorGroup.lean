import FirstBatch.IV.AppendixColor

/-! # Appendix C.3. Independence for products at different cells

The endpoint types for red and blue are fixed for the entire family.
No independence between the four choices of these types is used.
-/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset
open Collision (Cell)
open scoped ENNReal NNReal Classical
noncomputable section

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Bool × κ → Ω → ℕ}

lemma paired (mX : ∀ j, Measurable (X j)) (hX : iIndepFun X P) :
    iIndepFun (fun i ω => (X (true,i) ω, X (false,i) ω)) P := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro T E hE
  clear hE
  let F := fun i ω => (X (true,i) ω,X (false,i) ω)
  let W := fun s : Finset κ => (univ : Finset Bool) ×ˢ s
  let vec := fun s ω (j : W s) => X j.val ω
  let box := fun s => {v : (W s → ℕ) | ∀ i : s,
    (v ⟨(true,i.val),mem_product.mpr ⟨mem_univ _,i.property⟩⟩,
     v ⟨(false,i.val),mem_product.mpr ⟨mem_univ _,i.property⟩⟩) ∈ E i.val}
  have eq (s) : vec s ⁻¹' box s = ⋂ i ∈ s, F i ⁻¹' E i := by
    ext ω
    simp [vec,box,F]
  have ms (s) : MeasurableSet (box s) := (Set.to_countable _).measurableSet
  change P (⋂ i ∈ T, F i ⁻¹' E i) = ∏ i ∈ T, P (F i ⁻¹' E i)
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : Disjoint (W {i}) (W s) := by
      apply disjoint_left.mpr
      rintro ⟨t,j⟩ hj hk
      have h := mem_singleton.mp (mem_product.mp hj).2
      exact hi (h ▸ (mem_product.mp hk).2)
    have hv : IndepFun (vec {i}) (vec s) P := hX.indepFun_finset _ _ hd mX
    have he := hv.measure_inter_preimage_eq_mul (box {i}) (box s) (ms _) (ms _)
    rw [eq,eq,ih] at he
    simpa [hi] using he

variable {A : ℕ → Ω → Cloud} {n : ℕ}

theorem mixed_indep (h : Process P A volume) (b n : ℕ) (R : ℝ) (s t : Bool) :
    iIndepFun (fun i : Cell n => mixed A b R s t i) (P.prod (marks (Edge n))) := by
  let q := fun c : Bool => if c then s else t
  have hv := paired (fun j => endpoints_measurable h b R (q j.1) j.1 j.2)
    (type_independent h b n R q)
  exact hv.comp (fun _ z => (z.1:ℝ)*(z.2:ℝ)) (fun _ => measurable_of_countable _)

omit [IsProbabilityMeasure P] in
lemma mixed_measurable (h : Process P A volume) (b : ℕ) (R : ℝ) (s t : Bool) (i : Cell n) :
    Measurable (mixed A b R s t i) := by
  have m := measurable_of_countable (fun k : ℕ => (k:ℝ))
  exact (m.comp (endpoints_measurable h b R s true i)).mul
    (m.comp (endpoints_measurable h b R t false i))

omit [MeasurableSpace Ω] in
lemma mixed_nonneg (A : ℕ → Ω → Cloud) (b : ℕ) (R : ℝ) (s t : Bool)
    (i : Cell n) (w : Ω × Marks (Edge n)) :
    0 ≤ mixed A b R s t i w := by unfold mixed; positivity

end
end FirstBatch.IV.Poisson.ItemColor
