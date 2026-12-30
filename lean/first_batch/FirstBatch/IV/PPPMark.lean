import FirstBatch.IV.PPPDiscrepancy
import FirstBatch.IV.PPPIndependent

/-! # A marked Poisson row and its multiplicative tests

Each row carries its own auxiliary coin and fallback label, in addition to
the Poisson count and a sequence of independent positions. The coin and
fallback have no effect on the point counts. -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory PPP Finset
open scoped Classical NNReal ENNReal
noncomputable section

abbrev Draw := Discrepancy.Trial × (ℕ → Plane) × ℕ
abbrev Family (ι : Type*) := ι → Draw

structure Batch where
  size : ℝ≥0
  locations : Measure Plane
  [prob_loc : IsProbabilityMeasure locations]
  coin : Measure Bool
  [prob_coin : IsProbabilityMeasure coin]
  fallback : Measure ℕ
  [prob_fallback : IsProbabilityMeasure fallback]

attribute [instance] Batch.prob_loc Batch.prob_coin Batch.prob_fallback

def row (x : Draw) : Row := (x.1.1,x.2.1)

lemma row_measurable : Measurable row :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

namespace Batch
variable (b : Batch)
def start : Measure Discrepancy.Trial := (poissonMeasure b.size).prod b.coin
def points : Measure (ℕ → Plane) := Measure.infinitePi (fun _ => b.locations)
def rest : Measure ((ℕ → Plane) × ℕ) := b.points.prod b.fallback
def law : Measure Draw := b.start.prod b.rest

instance start_prob : IsProbabilityMeasure b.start := by unfold start; infer_instance
instance points_prob : IsProbabilityMeasure b.points := by unfold points; infer_instance
instance rest_prob : IsProbabilityMeasure b.rest := by unfold rest; infer_instance
instance law_prob : IsProbabilityMeasure b.law := by unfold law; infer_instance

lemma map_row : b.law.map row = (poissonMeasure b.size).prod b.points := by
  have h₁ : b.start.map Prod.fst = poissonMeasure b.size := Measure.fst_prod
  have h₂ : b.rest.map Prod.fst = b.points := Measure.fst_prod
  exact (Measure.map_prod_map b.start b.rest measurable_fst measurable_fst).symm.trans
    (by rw [h₁,h₂])

lemma map_first : b.law.map Prod.fst = b.start := Measure.fst_prod
lemma map_rest : b.law.map Prod.snd = b.rest := Measure.snd_prod

lemma map_count : b.law.map (fun x => x.1.1) = poissonMeasure b.size := by
  change b.law.map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map (f := Prod.fst) (g := Prod.fst) measurable_fst measurable_fst,
    map_first]
  exact Measure.fst_prod

lemma map_points : b.law.map (fun x => x.2.1) = b.points := by
  change b.law.map (Prod.fst ∘ Prod.snd) = _
  rw [← Measure.map_map (f := Prod.snd) (g := Prod.fst) measurable_fst measurable_snd,
    map_rest]
  exact Measure.fst_prod

lemma map_location (k : ℕ) : b.law.map (fun x => x.2.1 k) = b.locations := by
  change b.law.map ((fun y : ℕ → Plane => y k) ∘ fun x => x.2.1) = _
  rw [← Measure.map_map (f := fun x : Draw => x.2.1) (g := fun y => y k)
      (measurable_pi_apply k) (measurable_fst.comp measurable_snd),map_points]
  exact (projection (fun _ : ℕ => b.locations) k).map_eq

lemma first_rest_indep : IndepFun Prod.fst Prod.snd b.law := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable,map_first,map_rest]
  exact Measure.map_id

lemma first_points_indep : IndepFun Prod.fst (fun x : Draw => x.2.1) b.law :=
  b.first_rest_indep.comp measurable_id measurable_fst

lemma first_location_indep (k : ℕ) : IndepFun Prod.fst (fun x : Draw => x.2.1 k) b.law :=
  b.first_points_indep.comp measurable_id (measurable_pi_apply k)

lemma locations_indep : iIndepFun (fun k (x : Draw) => x.2.1 k) b.law := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t ht
  have h : b.points (⋂ k ∈ s, (fun y : ℕ → Plane => y k) ⁻¹' t k) =
      ∏ k ∈ s, b.points ((fun y : ℕ → Plane => y k) ⁻¹' t k) :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (projections_indep (fun _ : ℕ => b.locations)) s ht
  have m : MeasurableSet (⋂ k ∈ s, (fun y : ℕ → Plane => y k) ⁻¹' t k) :=
    Finset.measurableSet_biInter _ fun k hk => measurable_pi_apply k (ht k hk)
  have m' : Measurable (fun x : Draw => x.2.1) := measurable_fst.comp measurable_snd
  rw [← map_points,Measure.map_apply m' m] at h
  simp only [Set.preimage_iInter,Set.preimage_preimage] at h
  refine h.trans (Finset.prod_congr rfl fun k hk => ?_)
  rw [Measure.map_apply m' (measurable_pi_apply k (ht k hk))]
  rfl

lemma test {f : Plane → ℂ} (mf : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1) :
    (∫ x, rowTest f (row x) ∂b.law) =
      Complex.exp ((b.size:ℂ) * ((∫ p, f p ∂b.locations)-1)) := by
  rw [← integral_map row_measurable.aemeasurable
    (measurable_rowTest mf).aestronglyMeasurable,map_row]
  have h : Integrable (rowTest f) ((poissonMeasure b.size).prod b.points) :=
    integrable_bounded (measurable_rowTest mf) (rowTest_bound hf)
  have ha : ‖∫ p, f p ∂b.locations‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := b.locations) (f := f) (ae_of_all _ hf)
  have he (k : ℕ) : (∫ y, rowTest f (k,y) ∂b.points) = (∫ p, f p ∂b.locations)^k := by
    simpa only [points,rowTest,Finset.prod_const,Finset.card_range] using
      product_mean (fun _ : ℕ => b.locations) (range k) (fun _ => f) (fun _ => mf)
  rw [integral_prod _ h]
  simp_rw [he]
  exact poisson_pgf _ ha

end Batch

variable {ι : Type*}
def family (d : ι → Batch) : Measure (Family ι) := Measure.infinitePi (fun i => (d i).law)
instance family_prob (d : ι → Batch) : IsProbabilityMeasure (family d) := by
  unfold family
  infer_instance

def items (s : Finset ι) (D : Set Plane) (ω : Family ι) : ℕ :=
  ∑ i ∈ s, rowTally D (row (ω i))

lemma items_measurable (s : Finset ι) {D : Set Plane} (mD : MeasurableSet D) :
    Measurable (items s D) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_rowTally mD).comp (row_measurable.comp (measurable_pi_apply i))

lemma family_indep (d : ι → Batch) :
    iIndepFun (fun i (ω : Family ι) => ω i) (family d) :=
  projections_indep (fun i => (d i).law)

lemma family_proj (d : ι → Batch) (i : ι) :
    (family d).map (fun ω => ω i) = (d i).law :=
  (projection (fun i => (d i).law) i).map_eq

end
end FirstBatch.IV.Poisson.Marked
