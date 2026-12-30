import FirstBatch.IV.Skorokhod

/-! # From J₁ convergence to uniform-open inequalities at a continuous limit -/

open Filter Topology MeasureTheory
open scoped Classical

namespace FirstBatch.IV
noncomputable section

def J1Near (f g : Trajectory) (δ : ℝ) :=
  ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧ NearOn (Set.Icc 0 1) e id δ ∧
    NearOn (Set.Icc 0 1) (f ∘ e) g δ

def J1Interior (E : Set Trajectory) :=
  {f | ∃ δ > 0, ∀ g, J1Near g f δ → g ∈ E}

lemma J1Near.trans {f g h : Trajectory} {δ η : ℝ}
    (h₁ : J1Near f g δ) (h₂ : J1Near g h η) : J1Near f h (δ+η) := by
  obtain ⟨e,he₀,he₁,he,hf⟩ := h₁
  obtain ⟨d,hd₀,hd₁,hd,hg⟩ := h₂
  have hs : Set.MapsTo d (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    exact ⟨hd₀ ▸ d.monotone ht.1, hd₁ ▸ d.monotone ht.2⟩
  refine ⟨d.trans e, by simp [hd₀,he₀], by simp [hd₁,he₁], ?_, ?_⟩
  · intro t ht
    exact (abs_sub_le _ (d t) _).trans_lt (add_lt_add (he _ (hs ht)) (hd _ ht))
  · intro t ht
    exact (abs_sub_le _ (g (d t)) _).trans_lt (add_lt_add (hf _ (hs ht)) (hg _ ht))

lemma J1Interior_open (E : Set Trajectory) : J1Open (J1Interior E) := by
  intro f hf
  obtain ⟨δ,hd,hu⟩ := hf
  refine ⟨δ/2,half_pos hd,?_⟩
  intro g e he₀ he₁ he hge
  refine ⟨δ/2,half_pos hd,?_⟩
  intro v hv
  have hg : J1Near g f (δ/2) := ⟨e,he₀,he₁,he,hge⟩
  exact hu _ (by simpa only [add_halves] using hv.trans hg)

lemma J1Interior_subset (E : Set Trajectory) : J1Interior E ⊆ E := by
  intro f hf
  obtain ⟨δ,hd,hu⟩ := hf
  exact hu f ⟨OrderIso.refl ℝ,rfl,rfl,
    fun _ _ => by simpa using hd, fun _ _ => by simpa using hd⟩

lemma J1Interior_of_continuous {f : Trajectory} {E : Set Trajectory}
    (hc : ContinuousOn f (Set.Icc 0 1))
    (he : UniformOpen (Set.Icc 0 1) E) (hf : f ∈ E) : f ∈ J1Interior E := by
  obtain ⟨δ,hd,h₁⟩ := he _ hf
  obtain ⟨η,hη,h₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (δ/2) (half_pos hd)
  refine ⟨min η (δ/2),lt_min hη (half_pos hd),?_⟩
  rintro g ⟨e,he₀,he₁,het,hge⟩
  apply h₁
  intro t ht
  let s := e.symm t
  have hst : e s = t := e.apply_symm_apply t
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · rw [← e.le_iff_le, he₀,hst]
      exact ht.1
    · rw [← e.le_iff_le, he₁,hst]
      exact ht.2
  have h₃ := (het s hs).trans_le (min_le_left _ _)
  change |e s - s| < η at h₃
  rw [hst,abs_sub_comm] at h₃
  have h₄ := h₂ s hs t ht (by simpa [Real.dist_eq] using h₃)
  have h₅ := (hge s hs).trans_le (min_le_right _ _)
  change |g (e s)-f s| < δ/2 at h₅
  rw [hst] at h₅
  rw [Real.dist_eq] at h₄
  exact (abs_sub_le _ (f s) _).trans_lt ((add_lt_add h₅ h₄).trans_eq (add_halves _))

lemma J1Limit.to_uniform {ι Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Γ} {X : ι → Γ → Trajectory}
    {Q : Measure Ω} {Y : Ω → Trajectory}
    (h : J1Limit l P X Q Y) (hc : ∀ᵐ ω ∂Q, ContinuousOn (Y ω) (Set.Icc 0 1)) :
    PathLimit (Ω := fun _ => Γ) (Set.Icc 0 1) l (fun _ => P) X Q Y := by
  intro E he
  have hs : Y ⁻¹' E ≤ᵐ[Q] Y ⁻¹' (J1Interior E) := by
    filter_upwards [hc] with ω hω h'
    exact J1Interior_of_continuous hω he h'
  exact (measure_mono_ae hs).trans ((h.2.2 _ (J1Interior_open E)).trans
    (liminf_le_liminf (Eventually.of_forall fun _ =>
      measure_mono (Set.preimage_mono (J1Interior_subset E)))))

end
end FirstBatch.IV
