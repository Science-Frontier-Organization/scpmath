import FirstBatch.IV.PPPAdd
import Mathlib.MeasureTheory.Constructions.Projective

/-! # A.3 for arbitrary intensity. The product-Poisson size bias -/

namespace FirstBatch.IV.Poisson.AddOne.General
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

def up (j : ι) (x : ι → ℕ) := fun i => x i + if j = i then 1 else 0

omit [Fintype ι] in
lemma up_inj (j : ι) : Function.Injective (up j) := by
  intro x y h
  funext i
  exact Nat.add_right_cancel (show up j x i = up j y i from congrFun h i)

omit [Fintype ι] in
lemma up_range (j : ι) (x : ι → ℕ) (hx : x j ≠ 0) : ∃ y, up j y = x := by
  refine ⟨fun i => x i - if j = i then 1 else 0,?_⟩
  funext i
  by_cases h : j = i
  · subst i
    simp [up,Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]
  · simp [up,h]

lemma poisson_single_shift (r : ℝ≥0∞) (hr : r ≠ ⊤) (n : ℕ) :
    ((n+1:ℕ):ℝ≥0∞) * poissonMeasure r.toNNReal {n+1} =
      r * poissonMeasure r.toNNReal {n} := by
  let u := r.toNNReal
  have he : ((n+1:ℕ):ℝ) * poissonPMFReal u (n+1) = (u:ℝ) * poissonPMFReal u n := by
    rw [poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hf := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul u.coe_nonneg,ENNReal.ofReal_coe_nnreal] at hf
  unfold u at hf
  rw [ENNReal.coe_toNNReal hr] at hf
  rw [PPP.poisson_singleton,PPP.poisson_singleton]
  exact hf

lemma product_mass (u : ι → ℝ≥0∞) (x : ι → ℕ) :
    (Measure.pi (fun i => poissonMeasure (u i).toNNReal)) {x} =
      ∏ i, poissonMeasure (u i).toNNReal {x i} := by
  have he : ({x} : Set (ι → ℕ)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [he,Measure.pi_pi]

lemma product_shift (u : ι → ℝ≥0∞) (hu : ∀ i, u i ≠ ⊤) (j : ι) (x : ι → ℕ) :
    (up j x j : ℝ≥0∞) * (Measure.pi (fun i => poissonMeasure (u i).toNNReal)) {up j x} =
      u j * (Measure.pi (fun i => poissonMeasure (u i).toNNReal)) {x} := by
  rw [product_mass,product_mass,← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ (fun i => poissonMeasure (u i).toNNReal {x i}) (mem_univ j)]
  have hj : up j x j = x j + 1 := by simp [up]
  rw [hj,← mul_assoc,poisson_single_shift _ (hu _),mul_assoc]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  have hne := (mem_erase.mp hi).1.symm
  simp [up,hne]

lemma weighted_mass {X : Ω → ι → ℕ} (mX : Measurable X) (j : ι) (x : ι → ℕ) :
    (weighted P (fun ω => (X ω j:ℝ))).map X {x} = (x j:ℝ≥0∞) * P.map X {x} := by
  have hm := mX (measurableSet_singleton x)
  rw [Measure.map_apply mX (measurableSet_singleton x),Measure.map_apply mX (measurableSet_singleton x),
    weighted,withDensity_apply _ hm]
  have he : ∀ᵐ ω ∂P.restrict (X ⁻¹' {x}), ENNReal.ofReal (X ω j:ℝ) = (x j:ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem hm] with ω hω
    rw [show X ω = x from hω,ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply_univ]

/-- For disjoint cells, weighting by the j-th count shifts exactly that coordinate. -/
theorem weighted_shift {X : Ω → ι → ℕ} {u : ι → ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤)
    (mX : Measurable X) (hX : P.map X = Measure.pi (fun i => poissonMeasure (u i).toNNReal))
    (j : ι) :
    (weighted P (fun ω => (X ω j:ℝ))).map X = u j • P.map (up j ∘ X) := by
  have hm := measurable_of_countable (up j)
  apply Measure.ext_of_singleton
  intro x
  rw [weighted_mass mX,Measure.smul_apply,smul_eq_mul,← Measure.map_map hm mX,
    Measure.map_apply hm (measurableSet_singleton x),hX]
  by_cases hx : x j = 0
  · have he : up j ⁻¹' {x} = ∅ := by
      ext y
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      exact fun hy => by simpa [up,hx] using congrFun hy j
    rw [he,measure_empty,hx,Nat.cast_zero,zero_mul,mul_zero]
  obtain ⟨y,rfl⟩ := up_range _ _ hx
  rw [show up j ⁻¹' {up j y} = {y} by ext a; exact (up_inj j).eq_iff]
  exact product_shift u hu j y

end
end FirstBatch.IV.Poisson.AddOne.General
