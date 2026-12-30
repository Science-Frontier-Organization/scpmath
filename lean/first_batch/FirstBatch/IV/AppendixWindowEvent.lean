import FirstBatch.IV.AppendixWindowWide

/-! # Appendix C.1. The simultaneous estimate for every sufficiently large h -/

namespace FirstBatch.IV.Windows.Wide
open MeasureTheory Finset Poisson
open scoped Classical
noncomputable section

variable {Γ Ω : Type*} {b n : ℕ} {h R : ℝ} {E : ℕ → Set Γ}
  {A : ℕ → Ω → Cloud}

def tested (E : ℕ → Set Γ) (b : ℕ) (h : ℝ) (r : ℕ) := E (sub b h r)

def enough (E : ℕ → Set Γ) (b n : ℕ) (h R : ℝ) : Set Γ :=
  {ω | ∀ i ≤ n, k h R ≤ (occupied (tested E b h) ω (block b h R i)).card}

def event (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (h R : ℝ) : Set (Sample b × Ω) :=
  good hb A n R ∩ {z | 16*h ≤ R ∧ z.1 ∈ enough (discHit hb) b n h R ∧
    z.2 ∈ enough (cloudHit A b) b n h R}

variable [MeasurableSpace Γ] {Q : Measure Γ}

lemma tested_rare (hb : 0 < b) (hh : 2*height b ≤ h) (he : RareEmpty Q E) :
    RareEmpty Q (tested E b h) := by
  intro T ht
  have e : {ω | ∀ r ∈ T, ω ∉ tested E b h r} =
      {ω | ∀ j ∈ T.image (sub b h), ω ∉ E j} := by
    ext ω
    simp [tested]
  rw [e]
  have hj (j) (hj : j ∈ T.image (sub b h)) : 0 < j := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact sub_pos hb hh (ht r hr)
  simpa only [card_image_of_injective _ (sub_inj hb hh)] using he _ hj

lemma enough_measurable (mE : ∀ r, MeasurableSet (E r)) (b n : ℕ) (h R : ℝ) :
    MeasurableSet (enough E b n h R) := by
  rw [enough,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ≤ n
  · simp only [hi,true_implies]
    exact (occupied_measurable (E := tested E b h) (fun _ => mE _) _)
      (Set.to_countable (Set.Ici (k h R))).measurableSet
  · simp [hi]

lemma single_failure [IsProbabilityMeasure Q] (hb : 0 < b) (hh : 2*height b ≤ h)
    (hR : 16*h ≤ R) (he : RareEmpty Q E) (n : ℕ) :
    Q.real (enough E b n h R)ᶜ ≤ ((n:ℝ)+1)*Real.exp (-(R/(32*h))) := by
  let bad (i : ℕ) := {ω | (occupied (tested E b h) ω (block b h R i)).card < k h R}
  have hs : (enough E b n h R)ᶜ ⊆ ⋃ i ∈ range (n+1), bad i := by
    intro ω hω
    simp only [enough,Set.mem_compl_iff,Set.mem_setOf_eq] at hω
    push_neg at hω
    obtain ⟨i,hi,he⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),he⟩
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun i _ => ((tested_rare hb hh he).sparse (fun _ hr => active hr)
    (count b h R i)).trans (decay (pos hb hh) hR)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]

variable [MeasurableSpace Ω] {P : Measure Ω} {T : Measure (Sample b × Ω)}

omit [MeasurableSpace Ω] in
lemma event_eq (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (hR : 16*h ≤ R) :
    event hb A n h R = good hb A n R ∩
      ((Prod.fst ⁻¹' enough (discHit hb) b n h R) ∩
       (Prod.snd ⁻¹' enough (cloudHit A b) b n h R)) := by
  ext
  simp [event,hR]

lemma event_measurable (p : Process P A volume) (hb : 0 < b) (n : ℕ) (h R : ℝ) :
    MeasurableSet (event hb A n h R) := by
  by_cases hR : 16*h ≤ R
  · rw [event_eq hb A n hR]
    exact (good_measurable p hb n R).inter
      ((measurable_fst (enough_measurable (discHit_measurable hb) ..)).inter
        (measurable_snd (enough_measurable (cloudHit_measurable p b) ..)))
  · simp [event,hR]

theorem equationC7 [IsProbabilityMeasure P] (p : Process P A volume) (hT : ExactCoupling b P T)
    (hb : 0 < b) (hh : 2*height b ≤ h) (hn : 0 < n) (R : ℝ) :
    T.real (event hb A n h R)ᶜ ≤ 8*(n:ℝ)^2*Real.exp (-(R/(32*h))) := by
  letI := hT.1
  have hp := pos hb hh
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases hR : 16*h ≤ R
  · rw [event_eq hb A n hR,Set.compl_inter,Set.compl_inter,← Set.preimage_compl,
      ← Set.preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have h₁ : Real.exp (-(R/(32*height b))) ≤ Real.exp (-(R/(32*h))) := by
      have hc := height_pos hb
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
        (by linarith) (by positivity) (by linarith)))
    have h₂ := (equation55 p hT hb hn R).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    refine (add_le_add h₂ (measureReal_union_le _ _)).trans ?_
    rw [hT.2.1.measureReal_preimage
          (enough_measurable (discHit_measurable hb) b n h R).compl.nullMeasurableSet,
        hT.2.2.measureReal_preimage
          (enough_measurable (cloudHit_measurable p b) b n h R).compl.nullMeasurableSet]
    refine (add_le_add le_rfl (add_le_add
      (single_failure hb hh hR (discrete_rare hb) n)
      (single_failure hb hh hR (cloud_rare p hb) n))).trans ?_
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have hs : R/(32*h) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he : 1/2 ≤ Real.exp (-(R/(32*h))) := by linarith [Real.add_one_le_exp (-(R/(32*h)))]
    refine (measureReal_mono (Set.subset_univ _)).trans ?_
    rw [measureReal_def,measure_univ,ENNReal.toReal_one]
    exact le_trans (by nlinarith : (1:ℝ) ≤ 8*(n:ℝ)^2*(1/2))
      (mul_le_mul_of_nonneg_left he (by positivity))

end
end FirstBatch.IV.Windows.Wide
