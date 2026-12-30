import FirstBatch.IV.PPPMatchSimple

/-! # Completing the short-slot process on the whole upper triangle -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {b n N : ℕ} {D : Set Plane}

lemma cloud_valid (b n : ℕ) (ω : Joint) (N : ℕ) (p : Plane) (h : p ∈ cloud b n N ω) :
    p ∈ triangle N := by
  rcases mem_cloud.mp h with h | h
  · exact h.2.2
  · exact PPP.cloud_valid ω.2 N p h.1

lemma cloud_consistent (b n : ℕ) (ω : Joint) (m N : ℕ) (hm : m ≤ N) :
    cloud b n m ω = (cloud b n N ω).filter (fun p => p.2 < (m:ℝ)) := by
  ext p
  rw [mem_cloud,mem_filter,mem_cloud,PPP.cloud_consistent ω.2 m N hm,mem_filter]
  constructor
  · rintro (⟨hp,hr,ht⟩ | ⟨⟨hp,ht⟩,hr⟩)
    · exact ⟨Or.inl ⟨hp,hr,PPP.triangle_mono hm ht⟩,ht.2.2⟩
    · exact ⟨Or.inr ⟨hp,hr⟩,ht⟩
  · rintro ⟨h,ht⟩
    rcases h with ⟨hp,hr,hN⟩ | ⟨hp,hr⟩
    · exact Or.inl ⟨hp,hr,hN.1,hN.2.1,ht⟩
    · exact Or.inr ⟨⟨hp,ht⟩,hr⟩

lemma cloud_distinct (hb : 0 < b) (n : ℕ) :
    ∀ᵐ ω ∂joint b n, ∀ N, separated (cloud b n N ω) := by
  have cross : ∀ᵐ ω ∂joint b n, ∀ i j, PPP.separate (point i ω.1) (PPP.mark j ω.2) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => cross_pair b n i j
  filter_upwards [(first_law b n).quasiMeasurePreserving.ae
    (simple_ae hb n (Discrepancy.cutoff n)),cross] with ω h₁ h₂
  intro N p hp q hq hpq
  rcases mem_cloud.mp hp with ⟨hx,hr,_⟩ | ⟨hx,_⟩ <;>
    rcases mem_cloud.mp hq with ⟨hy,hs,_⟩ | ⟨hy,_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact h₁ i j (fun h => hpq (by rw [h])) hs
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,j,_,_,rfl⟩ := PPP.mem_cloud.mp hy
    exact h₂ i j
  · obtain ⟨_,i,_,_,rfl⟩ := PPP.mem_cloud.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨h,h',g,g'⟩ := h₂ j i
    exact ⟨h.symm,g.symm,h'.symm,g'.symm⟩
  · exact PPP.cloud_separated ω.2 N p hx q hy hpq

lemma cloud_clear (hb : 0 < b) (n : ℕ) (u : ℝ) :
    ∀ᵐ ω ∂joint b n, ∀ N, clearAt (cloud b n N ω) u := by
  filter_upwards [(first_law b n).quasiMeasurePreserving.ae
    (points_clear hb n (Discrepancy.cutoff n) u),(second_law b n).quasiMeasurePreserving.ae
      (PPP.cloud_clear background u)] with ω h₁ h₂
  intro N p hp
  rcases mem_cloud.mp hp with ⟨hx,hr,_⟩ | ⟨hx,_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h₁ i hr
  · exact h₂ N p hx

lemma items_zero (s : Finset Source) (ω : Sample) (D : Set Plane) :
    items s D ω = 0 ↔ avoids (markedCloud s ω) D := by
  rw [items_addresses,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h p hp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    have hz := h a ha
    simp [PPP.hit,hd] at hz
  · intro h a ha
    exact if_neg (h _ (mem_image_of_mem _ ha))

lemma cloud_avoids (b n : ℕ) (hD : D ⊆ triangle N) :
    {ω | avoids (cloud b n N ω) D} =
      {x | items (both b n (Discrepancy.cutoff n)) (D ∩ region b n (Discrepancy.cutoff n)) x = 0}
        ×ˢ {y | avoids (PPP.cloud N y) (D \ region b n (Discrepancy.cutoff n))} := by
  ext ω
  simp only [Set.mem_setOf_eq,Set.mem_prod,items_zero]
  constructor
  · intro h
    refine ⟨fun p hp hd => h p ?_ hd.1,fun p hp hd => h p ?_ hd.1⟩
    · exact mem_cloud.mpr (Or.inl ⟨hp,hd.2,hD hd.1⟩)
    · exact mem_cloud.mpr (Or.inr ⟨hp,hd.2⟩)
  · rintro ⟨h₁,h₂⟩ p hp hd
    rcases mem_cloud.mp hp with ⟨hx,hr,_⟩ | ⟨hx,hr⟩
    · exact h₁ p hx ⟨hd,hr⟩
    · exact h₂ p hx ⟨hd,hr⟩

lemma avoidance (hb : 0 < b) (n : ℕ) (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    joint b n {ω | avoids (cloud b n N ω) D} = ENNReal.ofReal (Real.exp (-(volume D).toReal)) := by
  let R := Discrepancy.cutoff n
  let A := region b n R
  have mA : MeasurableSet A := region_measurable b n R
  have he := congrArg (fun μ : Measure ℕ => μ {0})
    (items_law (data b R) (both b n R) (mD.inter mA))
  dsimp only at he
  rw [Measure.map_apply (items_measurable _ (mD.inter mA)) (measurableSet_singleton _),
    PPP.poisson_zero,both_amount hb n R (mD.inter mA),Real.coe_toNNReal _ measureReal_nonneg,
    Set.inter_assoc,Set.inter_self] at he
  have h₀ : volume D ≠ ⊤ := ne_top_of_le_ne_top (PPP.area_finite _) (measure_mono hD)
  have h₁ : volume.real (D ∩ A) + volume.real (D \ A) = volume.real D := by
    have hd : Disjoint (D ∩ A) (D \ A) :=
      Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
    rw [← measureReal_union hd (mD.diff mA)
      (ne_top_of_le_ne_top h₀ (measure_mono Set.inter_subset_left))
      (ne_top_of_le_ne_top h₀ (measure_mono Set.diff_subset)),Set.inter_union_diff]
  rw [cloud_avoids b n hD,joint,Measure.prod_prod,
    PPP.avoidance background (mD.diff mA) (Set.diff_subset.trans hD)]
  change family (data b R) (items (both b n R) (D ∩ A) ⁻¹' {0}) *
    ENNReal.ofReal (Real.exp (-(volume.real (D \ A)))) = _
  rw [he,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← neg_add,h₁]
  rfl

/-- The process in the joint construction has homogeneous intensity one on
the entire unbounded domain. Its short part uses the actual coupled points. -/
theorem process (hb : 0 < b) (n : ℕ) : Process (joint b n) (cloud b n) volume where
  valid := ae_of_all _ (cloud_valid b n)
  consistent := ae_of_all _ (cloud_consistent b n)
  distinct := cloud_distinct hb n
  clear := cloud_clear hb n
  measurable N D mD hD := by
    rw [cloud_avoids b n hD]
    exact ((items_measurable _ (mD.inter (region_measurable _ _ _)))
      (measurableSet_singleton _)).prod
      (PPP.avoids_measurable (mD.diff (region_measurable _ _ _)) N)
  void _ _ mD hD := avoidance hb n mD hD

end
end FirstBatch.IV.Poisson.Marked
