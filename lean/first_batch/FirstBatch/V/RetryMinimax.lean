import FirstBatch.V.RetryLower
import FirstBatch.V.GeoCompare

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

/-- The class in §8.1 only observes paid failure/success records and
the outcomes on success. The estimator takes no distribution as input. -/
def adaptive (B : ℝ) : Set (History → ℝ) :=
  {f | ∃ g : Path → ℝ, Nonempty (Adaptive none B g) ∧ f = g ∘ observe}

def oracleClass (ν : Measure I) (B : ℝ) : Set (History → ℝ) :=
  {f | ∃ a : Policy f, a.Works ν B}

structure Between (ν : Measure I) (B : ℝ) (A : Set (History → ℝ)) : Prop where
  upper : ∀ g, Plan none B g → g ∘ observe ∈ A
  lower : A ⊆ oracleClass ν B

def rootRisk (ν : Measure I) (A : Set (History → ℝ)) := best A (UniformRMS ν)
def hpRisk (ν : Measure I) (A : Set (History → ℝ)) (δ : ℝ) :=
  best A (fun f r => UniformHP ν f r δ)

variable (ν : Measure I) {δ B : ℝ}

theorem adaptive_class (hb : 0 ≤ B) : Between ν B (adaptive B) where
  upper g p := ⟨g,⟨p.execute⟩,rfl⟩
  lower := by
    rintro _ ⟨g,⟨p⟩,rfl⟩
    exact ⟨liftPolicy (p.allocation hb),fun P _ _ => Policy.lift_expected _ _⟩

theorem oracle_class (B : ℝ) : Between ν B (oracleClass ν B) where
  upper _ p := ⟨liftPolicy p.allocation,fun _ _ _ => Policy.lift_expected _ _⟩
  lower := Set.Subset.rfl

theorem mixture (P : Measure Latent) [IsProbabilityMeasure P] (hp : propensities P = ν) :
    marginal (induced geoKernel P) = geoMix ν := by
  rw [induced_costs,hp]; rfl

theorem rms_uniform (hb : 0 < B) :
    UniformRMS ν (estimate none B ∘ observe) (5*rate B (geoMix ν)+mass none (geoMix ν)) := by
  intro P _ hp
  rw [←induced_mean geoKernel]
  exact quadratic_push (observe_law geoKernel P) (estimate_meas none B)
    (FirstBatch.V.rms_uniform _ _ hb _ (mixture ν P hp))

theorem hp_uniform (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    UniformHP ν (hpEstimate none B δ ∘ observe) (bound none B δ (geoMix ν)/2) δ := by
  intro P _ hp
  rw [←induced_mean geoKernel]
  exact within_push (observe_law geoKernel P) (hpPlan none hb hd hs).output
    (FirstBatch.V.hp_uniform _ _ hb hd hs _ (mixture ν P hp))

variable {ν} [IsProbabilityMeasure ν] {A : Set (History → ℝ)}

theorem bounds_rms (cls : Between ν B A) (hb : 0 < B) :
    retryRate B ν/128 ≤ rootRisk ν A ∧
    rootRisk ν A ≤ 5*rate B (geoMix ν)+mass none (geoMix ν) := by
  have hr := (rate_range (geoMix ν) B).1
  have hm := (mass_range (geoMix ν) none).1
  refine best_bounds (cls.upper _ (rmsPlan none hb)) (by positivity) (rms_uniform ν hb) ?_
  intro f hf r h g
  obtain ⟨a,w⟩ := cls.lower hf
  have k := a.eq812 hb h w g
  have q : √(10:ℝ) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  linarith [mul_le_mul_of_nonneg_right q h]

theorem bounds_hp (cls : Between ν B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    retryRate (B/confidenceLog δ) ν/32 ≤ hpRisk ν A δ ∧
    hpRisk ν A δ ≤ bound none B δ (geoMix ν)/2 := by
  have hr := (rate_range (geoMix ν) (B/confidenceLog δ)).1
  have hm := (mass_range (geoMix ν) none).1
  refine best_bounds (cls.upper _ (hpPlan none hb hd hs))
    (by unfold bound; positivity) (hp_uniform ν hb hd hs) ?_
  intro f hf r _ g
  obtain ⟨a,w⟩ := cls.lower hf
  exact a.eq811 hb hd hs w g

theorem length_upper (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    bound none B δ (geoMix ν) ≤ 2662411 * retryRate (B/confidenceLog δ) ν := by
  rw [bound,geo_mass]
  linarith [(geo_comparison ν (Purchase.set_scale hb hd hs).1).2,
    retryRate_atom ν (B/confidenceLog δ)]

/-- (8.2)–(8.3) even for the enlarged expected-budget oracle, with
the same constants for every propensity law including atoms at zero. -/
theorem theorem81 (cls : Between ν B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    retryRate B ν/128 ≤ rootRisk ν A ∧ rootRisk ν A ≤ 6*retryRate B ν ∧
    retryRate (B/confidenceLog δ) ν/32 ≤ hpRisk ν A δ ∧
    hpRisk ν A δ ≤ 2662411 * retryRate (B/confidenceLog δ) ν/2 := by
  have r := bounds_rms cls hb
  have p := bounds_hp cls hb hd hs
  refine ⟨r.1,r.2.trans ?_,p.1,p.2.trans (div_le_div_of_nonneg_right
    (length_upper hb hd hs) (by norm_num))⟩
  rw [geo_mass]
  linarith [(geo_comparison ν hb).2,retryRate_atom ν B]

theorem eq813 (cls : Between ν B A) (hb : 0 < B) :
    rate B (geoMix ν)/128 ≤ rootRisk ν A ∧ rootRisk ν A ≤ 12*√2*rate B (geoMix ν) := by
  have r := theorem81 cls hb (δ:=1/10) (by norm_num) le_rfl
  have e := geo_comparison ν hb
  refine ⟨(div_le_div_of_nonneg_right e.2 (by norm_num)).trans r.1,r.2.1.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left e.1 (show 0 ≤ 12*√2 by positivity)
  convert h using 1
  field_simp
  ring

#print axioms theorem81
#print axioms eq813

end Retry

end
end FirstBatch.V
