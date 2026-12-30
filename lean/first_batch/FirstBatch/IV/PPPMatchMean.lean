import FirstBatch.IV.PPPMatch

/-! # Matching the means on the same realization

The result is an identity on every measurable test region. -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal
noncomputable section

variable {b n i j : ℕ} {R : ℝ} {r : Index}

lemma one_slot_mass (b i : ℕ) (R : ℝ) (D : Set Plane) :
    (slot b i R).mass D = ∑ j ∈ admissible b i R, (uniform b i j).real D / i := by
  change ((admissible b i R).card:ℝ)/i * (mixture (admissible b i R) (uniform b i)).real D = _
  rw [div_mul_eq_mul_div,mixture_mean,Finset.sum_div]

lemma original_amount (b n : ℕ) (R : ℝ) (D : Set Plane) :
    amount (data b R) (original b n) D =
      ∑ r ∈ pairs b n R, (b:ℝ)/r.1 * (uniform b r.1 r.2).real D := by
  rw [amount,original,sum_map,Discrepancy.slots,sum_product,sum_pairs]
  refine sum_congr rfl fun i _ => ?_
  change ∑ _ ∈ Icc 1 b, (slot b i R).mass D =
    ∑ j ∈ admissible b i R, (b:ℝ)/i * (uniform b i j).real D
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,one_slot_mass,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma added_amount (hb : 0 < b) (n : ℕ) (R : ℝ) (D : Set Plane) :
    amount (data b R) (added b n R) D =
      ∑ r ∈ pairs b n R, (target b r.1 r.2 - (b:ℝ)/r.1) * (uniform b r.1 r.2).real D := by
  rw [amount,added,sum_map]
  refine sum_congr rfl fun r hr => ?_
  change (extra b r.1 r.2).mass D = _
  rw [Batch.mass,extra_size hb (pair_lt hr)]
  rfl

lemma uniform_other_box (hb : 0 < b) {s : Index} (h : r ≠ s) :
    (uniform b r.1 r.2).real (box b s.1 s.2) = 0 := by
  rw [Measure.real,uniform_apply hb,Set.disjoint_iff_inter_eq_empty.mp
    (box_disjoint hb h.symm),measure_empty,mul_zero,ENNReal.toReal_zero]

lemma uniform_same_box (hb : 0 < b) (i j : ℕ) :
    (uniform b i j).real (box b i j) = 1 := by
  rw [Measure.real,uniform_apply hb,Set.inter_self,
    ENNReal.inv_mul_cancel (box_pos hb _ _).ne' (box_finite b i j),ENNReal.toReal_one]

lemma one_slot_box (hb : 0 < b) (hj : j ∈ admissible b i R) :
    (slot b i R).mass (box b i j) = 1/(i:ℝ) := by
  rw [one_slot_mass,Finset.sum_eq_single_of_mem j hj]
  · rw [uniform_same_box hb]
  · intro k _ hk
    have hn : (i,k) ≠ (i,j) := fun he => hk (congrArg Prod.snd he)
    rw [uniform_other_box hb hn,zero_div]

lemma original_box (hb : 0 < b) (hr : r ∈ pairs b n R) :
    amount (data b R) (original b n) (box b r.1 r.2) = (b:ℝ)/r.1 := by
  rw [original_amount,Finset.sum_eq_single_of_mem r hr]
  · rw [uniform_same_box hb,mul_one]
  · intro t _ ht
    rw [uniform_other_box hb ht,mul_zero]

lemma added_box (hb : 0 < b) (hr : r ∈ pairs b n R) :
    amount (data b R) (added b n R) (box b r.1 r.2) = target b r.1 r.2 - (b:ℝ)/r.1 := by
  rw [added_amount hb,Finset.sum_eq_single_of_mem r hr]
  · rw [uniform_same_box hb,mul_one]
  · intro t _ ht
    rw [uniform_other_box hb ht,mul_zero]

theorem both_amount (hb : 0 < b) (n : ℕ) (R : ℝ) {D : Set Plane} (mD : MeasurableSet D) :
    amount (data b R) (both b n R) D = volume.real (D ∩ region b n R) := by
  have he : amount (data b R) (both b n R) D =
      amount (data b R) (original b n) D + amount (data b R) (added b n R) D :=
    sum_union (source_disjoint b n R)
  rw [he,original_amount,added_amount hb,region_sum hb n R mD,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← add_mul,add_sub_cancel, target_uniform hb]

theorem original_box_law (hb : 0 < b) (hr : r ∈ pairs b n R) :
    (prob b R).map (items (original b n) (box b r.1 r.2)) =
      poissonMeasure ((b:ℝ)/r.1).toNNReal := by
  rw [prob,items_law _ _ (box_measurable _ _ _),original_box hb hr]

theorem added_box_law (hb : 0 < b) (hr : r ∈ pairs b n R) :
    (prob b R).map (items (added b n R) (box b r.1 r.2)) =
      poissonMeasure (target b r.1 r.2 - (b:ℝ)/r.1).toNNReal := by
  rw [prob,items_law _ _ (box_measurable _ _ _),added_box hb hr]

theorem both_box_law (hb : 0 < b) (hr : r ∈ pairs b n R) :
    (prob b R).map (items (both b n R) (box b r.1 r.2)) =
      poissonMeasure (target b r.1 r.2).toNNReal := by
  rw [prob,items_law _ _ (box_measurable _ _ _),both_amount hb n R (box_measurable _ _ _),
    Set.inter_eq_left.mpr (box_subset_region hr),box_area]

theorem boxes_independent (hb : 0 < b) (n : ℕ) (R : ℝ) (s : Finset Source) :
    iIndepFun (fun r : pairs b n R => items s (box b r.val.1 r.val.2)) (prob b R) :=
  items_indep (data b R) _ (fun _ => box_measurable _ _ _)
    (fun _ _ h => box_disjoint hb (fun he => h (Subtype.ext he)))

/-- Unit intensity on the whole admissible region, including arbitrary
measurable test subsets. -/
theorem matched_counts {κ : Type*} [Fintype κ] (hb : 0 < b) (n : ℕ) (R : ℝ)
    {D : κ → Set Plane} (mD : ∀ i, MeasurableSet (D i))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    (prob b R).map (fun ω i => items (both b n R) (D i) ω) =
      Measure.pi (fun i => poissonMeasure (volume (D i ∩ region b n R)).toNNReal) := by
  rw [prob,items_joint_law _ _ mD hd]
  refine congrArg Measure.pi (funext fun i => congrArg poissonMeasure ?_)
  apply NNReal.eq
  rw [both_amount hb n R (mD i),Real.coe_toNNReal _ measureReal_nonneg,
    ENNReal.coe_toNNReal_eq_toReal]
  rfl

end
end FirstBatch.IV.Poisson.Marked
