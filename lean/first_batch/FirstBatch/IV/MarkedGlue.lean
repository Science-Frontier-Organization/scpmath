import FirstBatch.IV.ClockGlue

/-! # The marked-slot coupling with any prescribed homogeneous Poisson marginal -/

open MeasureTheory Filter
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson.Marked

noncomputable section
open ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : ℕ → Ω → Cloud} {b n : ℕ}

def linkedPair (b : ℕ) (z : Joint × Ω) : FirstBatch.IV.Sample b × Ω :=
  (ptr b z.1,z.2)

lemma linked_measurable (hb : 0 < b) :
    Measurable (linkedPair (Ω := Ω) b) :=
  ((ptr_law hb 0).measurable.comp measurable_fst).prodMk measurable_snd

lemma linked_exact (hb : 0 < b) {R : Measure (Joint × Ω)} [IsProbabilityMeasure R]
    (hx : MeasurePreserving Prod.fst R (joint b n)) (hy : MeasurePreserving Prod.snd R P) :
    ExactCoupling b P (R.map (linkedPair b)) := by
  have hm := linked_measurable (Ω := Ω) hb
  refine ⟨isProbabilityMeasure_map hm.aemeasurable,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩⟩
  · rw [Measure.map_map measurable_fst hm]
    exact ((ptr_law hb n).comp hx).map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact hy.map_eq

lemma prefixMax_congr {f g : ℕ → ℝ} (h : ∀ i ≤ n, f i = g i) :
    prefixMax f n = prefixMax g n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [prefixMax,prefixMax,ih (fun i hi => h i (hi.trans (Nat.le_succ n))),h _ le_rfl]

theorem linked_norm (p : Process P A volume) (hb : 0 < b)
    {R : Measure (Joint × Ω)} [IsProbabilityMeasure R]
    (hx : MeasurePreserving Prod.fst R (joint b n)) (hy : MeasurePreserving Prod.snd R P)
    (he : ∀ᵐ z ∂R, ∀ i ≤ n, F (cloud b n) z.1 (clock b (i+1)) = F A z.2 (clock b (i+1)))
    (q : ℝ≥0∞) :
    eLpNorm (discrepancy b n A) q (R.map (linkedPair b)) =
      eLpNorm (sampleError b n) q (joint b n) := by
  have hm := discrepancy_ae p (linked_exact hb hx hy).2.2 n
  have hl : MeasurePreserving (linkedPair b) R (R.map (linkedPair b)) :=
    ⟨linked_measurable hb,rfl⟩
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hl,
    ← eLpNorm_comp_measurePreserving (sampleError_measurable hb n).aestronglyMeasurable hx]
  refine eLpNorm_congr_ae ?_
  filter_upwards [he] with z hz
  change prefixMax (fun m => |L (history (ptr b z.1)) m - F A z.2 (clock b (m+1))|) n =
    prefixMax (fun m => |L (history (ptr b z.1)) m -
      F (cloud b n) z.1 (clock b (m+1))|) n
  exact prefixMax_congr fun i hi => by rw [hz i hi]

/-- The projection identifies all n+1 readings jointly. The joint law
chosen before the moment order is the same at every exponent. -/
theorem prescribed [IsProbabilityMeasure P] (p : Process P A volume) (hb : 0 < b) :
    ∃ T : ℕ → Measure (FirstBatch.IV.Sample b × Ω), UniformCouplings b P A T ∧
      ∀ n q, eLpNorm (discrepancy b n A) q (T n) =
        eLpNorm (sampleError b n) q (joint b n) := by
  choose R hR hx hy he using fun n => (process hb n).glue_clocks p b n
  letI : ∀ n, IsProbabilityMeasure (R n) := hR
  let T := fun n => (R n).map (linkedPair b)
  have hu (n) : ExactCoupling b P (T n) := linked_exact hb (hx n) (hy n)
  have hv (n q) : eLpNorm (discrepancy b n A) q (T n) =
      eLpNorm (sampleError b n) q (joint b n) := linked_norm p hb (hx n) (hy n) (he n) q
  refine ⟨T,⟨hu,fun r hr => ?_⟩,hv⟩
  obtain ⟨C,hC,hg⟩ := equation534 hb hr
  refine ⟨C,hC,fun n => ⟨⟨(discrepancy_ae p (hu n).2.2 n).aestronglyMeasurable,?_⟩,?_⟩⟩
  · rw [hv]
    exact (hg n).1.eLpNorm_lt_top
  · rw [hv]
    exact (hg n).2

end
end FirstBatch.IV.Poisson.Marked
