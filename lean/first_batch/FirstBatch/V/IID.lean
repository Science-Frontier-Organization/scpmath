import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The probability space for fresh cases and for independent groups.
All sample indices are zero-based.  The input space need not be countable. -/
namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

abbrev iid (μ : Measure α) [IsProbabilityMeasure μ] : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => μ)

variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem coord (i : ℕ) :
    MeasurePreserving (fun w : ℕ → α => w i) (iid μ) μ := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply _) hs]
  have h := Measure.infinitePi_pi (fun _ : ℕ => μ) (s:={i}) (t:=fun _ => s)
    (fun _ _ => hs)
  have e : (Set.pi (↑({i} : Finset ℕ)) (fun _ => s)) = (fun w : ℕ → α => w i) ⁻¹' s := by
    ext w
    simp [Set.pi]
  simpa [e] using h

theorem indep : iIndepFun (fun (i : ℕ) (w : ℕ → α) => w i) (iid μ) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S t ht
  have e : (⋂ i ∈ S, (fun w : ℕ → α => w i) ⁻¹' t i) = Set.pi (↑S) t := by
    ext w
    simp [Set.pi]
  rw [e, iid, Measure.infinitePi_pi _ ht]
  apply prod_congr rfl
  intro i hi
  rw [← Measure.map_apply (measurable_pi_apply _) (ht _ hi)]
  exact congrArg (fun ν : Measure α => ν (t i)) (coord μ i).map_eq.symm

theorem coord_int {Z : α → ℝ} (h : Integrable Z μ) (i : ℕ) :
    Integrable (fun w : ℕ → α => Z (w i)) (iid μ) :=
  ((coord μ i).integrable_comp h.aestronglyMeasurable).mpr h

theorem coord_mean {Z : α → ℝ} (h : Measurable Z) (i : ℕ) :
    ∫ w, Z (w i) ∂iid μ = ∫ x, Z x ∂μ := by
  rw [← integral_map (measurable_pi_apply _).aemeasurable h.aestronglyMeasurable]
  rw [(coord μ i).map_eq]

theorem coord_lp {Z : α → ℝ} (h : MemLp Z 2 μ) (i : ℕ) :
    MemLp (fun w : ℕ → α => Z (w i)) 2 (iid μ) :=
  h.comp_measurePreserving (coord μ i)

def swap (i j : ℕ) (w : ℕ → α) := w ∘ Equiv.swap i j

theorem swap_mean (i j : ℕ) (f : (ℕ → α) → ℝ) :
    ∫ w, f (swap i j w) ∂iid μ = ∫ w, f w ∂iid μ := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ => α) (Equiv.swap i j)
  have m : MeasurePreserving e (iid μ) (iid μ) :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) (Equiv.swap i j)⟩
  have he : (⇑e) = swap (α:=α) i j := by
    funext w k
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, swap]
  simpa only [he] using m.integral_comp e.measurableEmbedding f

omit [MeasurableSpace α] in
theorem swap_sum {i j n : ℕ} (hi : i < n) (hj : j < n) (w : ℕ → α) (X : α → ℝ) :
    (∑ k ∈ range n, X (swap i j w k)) = ∑ k ∈ range n, X (w k) := by
  refine sum_bijective _ (Equiv.swap i j).bijective ?_ (fun _ _ => rfl)
  intro k
  simp only [mem_range,Equiv.swap_apply_def]
  split_ifs <;> omega


end
end FirstBatch.V
