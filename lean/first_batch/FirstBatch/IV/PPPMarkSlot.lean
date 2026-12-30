import FirstBatch.IV.PPPMarkMix
import FirstBatch.IV.PPPMarkCounts

/-! # The shared first mark, Bernoulli-only mark, and long fallback -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal unitInterval
noncomputable section

variable {b i : ℕ} {R : ℝ}

def long (b i : ℕ) (R : ℝ) := range i \ admissible b i R

def slot (b i : ℕ) (R : ℝ) : Batch where
  size := rate (rates b R (i,0))
  locations := spread b i (admissible b i R)
  coin := Discrepancy.coin (rates b R (i,0))
  fallback := discrete (long b i R)

def pointer (b : ℕ) (x : Draw) : ℕ :=
  if bit x.1 then label b (x.2.1 0) else x.2.2

lemma pointer_measurable (b : ℕ) : Measurable (pointer b) := by
  have h : MeasurableSet {x : Draw | bit x.1 = true} :=
    ((measurable_of_countable bit).comp measurable_fst) (measurableSet_singleton true)
  exact Measurable.ite h
    ((label_measurable b).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))) (measurable_snd.comp measurable_snd)

lemma pointer_of_count {x : Draw} (b : ℕ) (hx : 0 < count x.1) :
    pointer b x = label b (x.2.1 0) := if_pos (bit_of_pos hx)

lemma pointer_of_free {x : Draw} (b : ℕ) (hx : bit x.1 = true) :
    pointer b x = label b (x.2.1 0) := if_pos hx

lemma pointer_of_long {x : Draw} (b : ℕ) (hx : bit x.1 = false) :
    pointer b x = x.2.2 := by simp [pointer,hx]

lemma slot_start (b i : ℕ) (R : ℝ) :
    (slot b i R).start = trial (rates b R (i,0)) := rfl

lemma long_rate (b : ℕ) (hi : 0 < i) (R : ℝ) :
    1 - shortRate b i R = ((long b i R).card:ℝ)/i := by
  have h : admissible b i R ⊆ range i := filter_subset _ _
  rw [long,card_sdiff h,Nat.cast_sub (card_le_card h),card_range,shortRate]
  field_simp

lemma discrete_card (s : Finset ℕ) (k : ℕ) :
    (s.card:ℝ) * (discrete s).real {k} = if k ∈ s then 1 else 0 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  rw [discrete_singleton h]
  split
  · exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr h).ne')
  · simp

lemma spread_card (hb : 0 < b) (i : ℕ) (s : Finset ℕ) (k : ℕ) :
    (s.card:ℝ) * (spread b i s).real {p | label b p = k} = if k ∈ s then 1 else 0 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  rw [spread_label hb i h]
  split
  · exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr h).ne')
  · simp

lemma slot_short (hb : 0 < b) (i : ℕ) (R : ℝ) (k : ℕ) :
    (slot b i R).law.real {x | bit x.1 = true ∧ pointer b x = k} =
      if k ∈ admissible b i R then 1/(i:ℝ) else 0 := by
  have he : {x : Draw | bit x.1 = true ∧ pointer b x = k} =
      {x | bit x = true} ×ˢ ({y : ℕ → Plane | label b (y 0) = k} ×ˢ (Set.univ : Set ℕ)) := by
    ext x
    by_cases h : bit x.1 = true <;> simp [pointer,h]
  let d := slot b i R
  have hm := (PPP.projection (fun _ : ℕ => d.locations) 0).map_eq
  have h' : d.points.real {y | label b (y 0) = k} =
      d.locations.real {p | label b p = k} := by
    have hs : MeasurableSet {p | label b p = k} :=
      (label_measurable b) (measurableSet_singleton k)
    rw [Measure.real,Measure.real,← hm,Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Plane) 0) hs]
    rfl
  rw [he,Batch.law,measureReal_prod_prod,Batch.rest,measureReal_prod_prod,
    measureReal_univ_eq_one,mul_one,h',slot_start,trial_bit]
  change ((admissible b i R).card:ℝ)/i *
    (spread b i (admissible b i R)).real {p | label b p = k} = _
  rw [div_mul_eq_mul_div,spread_card hb]
  split <;> simp

lemma slot_long (b : ℕ) (hi : 0 < i) (R : ℝ) (k : ℕ) :
    (slot b i R).law.real {x | bit x.1 = false ∧ pointer b x = k} =
      if k ∈ long b i R then 1/(i:ℝ) else 0 := by
  have he : {x : Draw | bit x.1 = false ∧ pointer b x = k} =
      {x | bit x = false} ×ˢ ((Set.univ : Set (ℕ → Plane)) ×ˢ {k}) := by
    ext x
    cases h : bit x.1 <;> simp [pointer,h]
  rw [he,Batch.law,measureReal_prod_prod,Batch.rest,measureReal_prod_prod,
    measureReal_univ_eq_one,one_mul,slot_start,trial_false]
  change (1 - shortRate b i R) * (discrete (long b i R)).real {k} = _
  rw [long_rate b hi R,div_mul_eq_mul_div,discrete_card]
  split <;> simp

/-- The unconditional discrete pointer has exactly the original uniform law. -/
theorem slot_pointer (hb : 0 < b) (hi : 0 < i) (R : ℝ) (k : ℕ) :
    (slot b i R).law.real {x | pointer b x = k} =
      if k < i then 1/(i:ℝ) else 0 := by
  let A := {x : Draw | bit x.1 = true ∧ pointer b x = k}
  let B := {x : Draw | bit x.1 = false ∧ pointer b x = k}
  have he : {x | pointer b x = k} = A ∪ B := by
    ext x
    cases h : bit x.1 <;> simp [A,B,h]
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x h h' => ?_
    exact (by decide : true ≠ false) (h.1.symm.trans h'.1)
  have hm : MeasurableSet B := ((measurable_of_countable bit).comp measurable_fst
    (measurableSet_singleton false)).inter (pointer_measurable b (measurableSet_singleton k))
  rw [he,measureReal_union hd hm,slot_short hb,slot_long b hi]
  by_cases h : k ∈ admissible b i R
  · have hki : k < i := mem_range.mp (mem_of_mem_filter k h)
    simp [long,h,hki]
  · simp [long,h]

lemma no_admissible (h : admissible b i R = ∅) :
    ∀ᵐ x ∂(slot b i R).law, count x.1 = 0 ∧ bit x.1 = false := by
  have hr : rates b R (i,0) = 0 := by
    apply Subtype.ext
    simp [rates,shortRate,h]
  have h₁ := endpoints.1
  rw [← hr,← slot_start,← Batch.map_first] at h₁
  exact ae_of_ae_map measurable_fst.aemeasurable h₁

end
end FirstBatch.IV.Poisson.Marked
