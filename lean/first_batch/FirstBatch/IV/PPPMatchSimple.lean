import FirstBatch.IV.PPPMatchWindow

/-! # Simplicity of the matched points and endpoint separation -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {b n : ℕ} {R : ℝ} {a a' : Address}

lemma position_law (d : Batch) (k : ℕ) :
    MeasurePreserving (fun x : Draw => x.2.1 k) d.law d.locations :=
  ⟨(measurable_pi_apply _).comp (measurable_fst.comp measurable_snd),d.map_location k⟩

lemma point_law (d : Source → Batch) (a : Address) :
    MeasurePreserving (point a) (family d) (d a.1).locations :=
  (position_law (d a.1) a.2).comp (PPP.projection (fun i => (d i).law) a.1)

lemma point_pair (d : Source → Batch) (hne : a ≠ a') :
    MeasurePreserving (fun ω => (point a ω,point a' ω)) (family d)
      ((d a.1).locations.prod (d a'.1).locations) := by
  rcases a with ⟨i,k⟩
  rcases a' with ⟨i',k'⟩
  by_cases h : i = i'
  · subst i'
    have hk : k ≠ k' := fun e => hne (by rw [e])
    have hp : MeasurePreserving (fun x : Draw => x.2.1) (d i).law (d i).points :=
      ⟨measurable_fst.comp measurable_snd,(d i).map_points⟩
    exact ((PPP.projection_pair (fun _ : ℕ => (d i).locations) hk).comp hp).comp
      (PPP.projection (fun i => (d i).law) i)
  · exact ((position_law (d i) k).prod (position_law (d i') k')).comp
      (PPP.projection_pair (fun i => (d i).law) h)

lemma volume_clear (u : ℝ) :
    ∀ᵐ p : Plane ∂volume, p.1 ≠ u ∧ p.2 ≠ u := by
  have h₁ : ∀ᵐ p : Plane ∂volume, p.1 ≠ u := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {p : Plane | p.1 = u} = ({u} : Set ℝ) ×ˢ (Set.univ : Set ℝ) by ext; simp]
    rw [PPP.volume_rectangle,measure_singleton,zero_mul]
  have h₂ : ∀ᵐ p : Plane ∂volume, p.2 ≠ u := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {p : Plane | p.2 = u} = (Set.univ : Set ℝ) ×ˢ ({u} : Set ℝ) by ext; simp]
    rw [PPP.volume_rectangle,measure_singleton,mul_zero]
  exact h₁.and h₂

/-- In a row with no admissible label the unused sequence is constant
at the origin, which lies outside every admissible region. -/
lemma batch_clear (hb : 0 < b) (n : ℕ) (R : ℝ) (i : Source) (u : ℝ) :
    ∀ᵐ p ∂(data b R i).locations, p ∈ region b n R → p.1 ≠ u ∧ p.2 ≠ u := by
  let D := {p : Plane | ¬(p ∈ region b n R → p.1 ≠ u ∧ p.2 ≠ u)}
  have hd : volume D = 0 := by
    apply ae_iff.mp
    filter_upwards [volume_clear u] with p h
    exact fun _ => h
  rw [ae_iff]
  change (data b R i).locations D = 0
  rcases i with i | i
  · rw [data_inl]
    change spread b i.1 (admissible b i.1 R) D = 0
    by_cases h : (admissible b i.1 R).Nonempty
    · exact mixture_null _ h (fun _ _ => uniform_null hb _ _ hd)
    have hz : (default : Plane) ∉ D := by
      intro hx
      exact hx (fun h' => (lt_irrefl _ (region_valid h').2.1).elim)
    rw [spread,mixture,if_neg h,Measure.dirac_apply,Set.indicator_of_not_mem hz]
  · rw [data_inr]
    exact uniform_null hb _ _ hd

lemma batch_separate (hb : 0 < b) (n : ℕ) (R : ℝ) (i j : Source) :
    ∀ᵐ x ∂(data b R i).locations.prod (data b R j).locations,
      x.2 ∈ region b n R → PPP.separate x.1 x.2 := by
  have h : MeasurableSet {x : Plane × Plane | x.2 ∈ region b n R → PPP.separate x.1 x.2} := by
    simp only [imp_iff_not_or,Set.setOf_or]
    exact (measurable_snd (region_measurable b n R)).compl.union PPP.separate_measurable
  rw [Measure.ae_prod_iff_ae_ae h]
  refine ae_of_all _ fun p => ?_
  filter_upwards [batch_clear hb n R j p.1,batch_clear hb n R j p.2] with q h₁ h₂
  intro hq
  exact ⟨(h₁ hq).1.symm,(h₁ hq).2.symm,(h₂ hq).1.symm,(h₂ hq).2.symm⟩

def simple (b n : ℕ) (R : ℝ) (ω : Sample) :=
  ∀ a a', a ≠ a' → point a' ω ∈ region b n R → PPP.separate (point a ω) (point a' ω)

lemma simple_ae (hb : 0 < b) (n : ℕ) (R : ℝ) :
    ∀ᵐ ω ∂prob b R, simple b n R ω := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => (h hij).elim
  have h := (point_pair (data b R) hij).quasiMeasurePreserving.ae (batch_separate hb n R i.1 j.1)
  filter_upwards [h] with ω hω
  exact fun _ => hω

lemma points_clear (hb : 0 < b) (n : ℕ) (R : ℝ) (u : ℝ) :
    ∀ᵐ ω ∂prob b R, ∀ i, point i ω ∈ region b n R →
      (point i ω).1 ≠ u ∧ (point i ω).2 ≠ u :=
  ae_all_iff.mpr fun i => (point_law (data b R) i).quasiMeasurePreserving.ae
    (batch_clear hb n R i.1 u)

lemma cross_pair (b n : ℕ) (i : Address) (j : PPP.Index) :
    ∀ᵐ ω ∂joint b n, PPP.separate (point i ω.1) (PPP.mark j ω.2) := by
  have hs : ∀ᵐ x ∂((data b (Discrepancy.cutoff n) i.1).locations).prod
      (PPP.location background j.1), PPP.separate x.1 x.2 := by
    rw [Measure.ae_prod_iff_ae_ae PPP.separate_measurable]
    refine ae_of_all _ fun p => ?_
    filter_upwards [PPP.location_clear background j.1 p.1,
      PPP.location_clear background j.1 p.2] with q h₁ h₂
    exact ⟨h₁.1.symm,h₁.2.symm,h₂.1.symm,h₂.2.symm⟩
  exact ((point_law (data b (Discrepancy.cutoff n)) i).prod
    (PPP.mark_projection background j)).quasiMeasurePreserving.ae hs

end
end FirstBatch.IV.Poisson.Marked
