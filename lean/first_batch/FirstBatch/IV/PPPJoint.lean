import FirstBatch.IV.PPPProcess

/-! # Joint generating functions of counts on disjoint sets -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] {D : ι → Set Plane} {z : ι → ℂ}

def tint (D : ι → Set Plane) (z : ι → ℂ) (p : Plane) :=
  ∏ i, z i ^ hit (D i) p

lemma tint_measurable (mD : ∀ i, MeasurableSet (D i)) (z : ι → ℂ) :
    Measurable (tint D z) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_of_countable (fun k : ℕ => z i ^ k)).comp (measurable_hit (mD i))

lemma tint_norm (D : ι → Set Plane) (hz : ∀ i, ‖z i‖ ≤ 1) (p : Plane) :
    ‖tint D z p‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => norm_pow_one (hz i) _))

lemma tint_expand (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (z : ι → ℂ)
    (p : Plane) :
    tint D z p = 1 + ∑ i, (D i).indicator (fun _ => z i - 1) p := by
  by_cases h : ∃ i, p ∈ D i
  · obtain ⟨i,hi⟩ := h
    have hn (j) (hj : j ≠ i) : p ∉ D j := fun hx =>
      (Set.disjoint_left.mp (hd hj)) hx hi
    rw [tint,Finset.prod_eq_single i,Finset.sum_eq_single i]
    · simp [hit,hi]
    · intro j _ hj
      simp [hn j hj]
    · simp
    · intro j _ hj
      simp [hit,hn j hj]
    · simp
  · push_neg at h
    simp [tint,hit,h]

lemma tint_mean (μ : Measure Plane) [IsProbabilityMeasure μ]
    (mD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (z : ι → ℂ) :
    (∫ p, tint D z p ∂μ) = 1 + ∑ i, (μ.real (D i):ℂ) * (z i-1) := by
  have hi (i) : Integrable ((D i).indicator (fun _ => z i - 1)) μ :=
    (integrable_const _).indicator (mD i)
  simp_rw [tint_expand hd z]
  rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun i _ => hi i)),
    integral_finset_sum _ (fun i _ => hi i)]
  simp only [integral_indicator_const _ (mD _),Complex.real_smul]
  simp

lemma tint_product (D : ι → Set Plane) (z : ι → ℂ) (C : Cloud) :
    (∏ p ∈ C, tint D z p) = ∏ i, z i ^ countIn (D i) C := by
  unfold tint
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [countIn,Finset.card_filter,Finset.prod_pow_eq_pow_sum]
  rfl

variable (S : Source)

lemma tint_layer (n : ℕ) (mD : ∀ i, MeasurableSet (D i))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (z : ι → ℂ) :
    (rate S n:ℂ) * ((∫ p, tint D z p ∂location S n)-1) =
    ∑ i, (S.μ.real (D i ∩ shell n):ℂ) * (z i - 1) := by
  rw [tint_mean _ mD hd,add_sub_cancel_left,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← rate_location S n (D i),Complex.ofReal_mul]

lemma joint_pgf {N : ℕ} (mD : ∀ i, MeasurableSet (D i))
    (hD : ∀ i, D i ⊆ triangle N) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ ω, ∏ i, z i ^ countIn (D i) (cloud N ω) ∂sampleLaw S) =
    ∏ i, Complex.exp ((S.μ.real (D i):ℂ) * (z i - 1)) := by
  simp_rw [← tint_product D z]
  rw [cloud_test S (tint_measurable mD z) (tint_norm D hz)]
  simp_rw [tint_layer S _ mD hd z]
  rw [Finset.sum_comm,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Complex.ofReal_sum,shell_sum S N _ (mD i),Set.inter_eq_left.mpr (hD i)]

end
end FirstBatch.IV.Poisson.PPP
