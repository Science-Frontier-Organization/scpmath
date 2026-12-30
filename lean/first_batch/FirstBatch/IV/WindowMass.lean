import FirstBatch.IV.CloudWitness
import FirstBatch.IV.DiscWitness
import FirstBatch.IV.PPPDiscrepancyMoment
import FirstBatch.IV.PPPWindow

/-! # Polynomial moment bounds for the total number of intervals up to the horizon -/

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n m i j k N : ℕ} {D : Set Plane}

def mass (A : ℕ → Ω → Cloud) (b n : ℕ) (z : Sample b × Ω) :=
  (n:ℝ)*b + (cloudPrefix A b n z.2).card

lemma mass_nonneg (A : ℕ → Ω → Cloud) (b n : ℕ) (z : Sample b × Ω) :
    0 ≤ mass A b n z := by unfold mass; positivity

def massUpper (b k n : ℕ) := combine k (((n:ℝ)*b)^k)
  (PPP.momentConst k * (1+2*(b:ℝ)*(n+1))^k)

lemma mass_upper (b k : ℕ) : Bound sizeScale k (massUpper b k) := by
  have h₁ : Bound sizeScale 1 (fun n => (n:ℝ)*b) :=
    size_bound.right (Nat.cast_nonneg _)
  have h₂ : Bound sizeScale 1 (fun n => 1+2*(b:ℝ)*(n+1)) :=
    (Bound.const _ _ zero_le_one).add (size_succ_bound.left (by positivity))
  have h₃ := ((h₁.pow k).join ((h₂.pow k).left (PPP.momentConst_nonneg k)) k)
  simpa only [one_mul] using h₃

variable [MeasurableSpace Ω] {P : Measure Ω} {T : Measure (Sample b × Ω)}

lemma prefix_measurable (p : Process P A volume) (b n : ℕ) :
    Measurable (fun ω => (cloudPrefix A b n ω).card) := by
  have ht : clock b (n+1) < horizon b n := by linarith [horizon_ge b n]
  simpa only [count_wedge] using
    p.count_measurable (wedge_measurable 0 _) (wedge_subset le_rfl ht)

lemma mass_measurable (p : Process P A volume) (b n : ℕ) :
    Measurable (mass A b n) :=
  measurable_const.add ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp
    ((prefix_measurable p b n).comp measurable_snd))

variable [IsProbabilityMeasure P]

lemma count_moment (p : Process P A volume)
    (md : MeasurableSet D) (hd : D ⊆ triangle N) (k : ℕ) :
    Integrable (fun ω => (countIn D (A N ω):ℝ)^k) P ∧
    (∫ ω, (countIn D (A N ω):ℝ)^k ∂P) ≤
      PPP.momentConst k * (1+volume.real D)^k := by
  obtain ⟨hi,he,_⟩ := PPP.poisson_power (volume D).toNNReal k
  rw [ENNReal.coe_toNNReal_eq_toReal] at he
  exact PPP.pullback_bound (p.count_measurable md hd) (p.count_law intensity_volume md hd) hi he

lemma prefix_moment (p : Process P A volume) (b n k : ℕ) :
    Integrable (fun ω => ((cloudPrefix A b n ω).card:ℝ)^k) P ∧
    (∫ ω, ((cloudPrefix A b n ω).card:ℝ)^k ∂P) ≤
      PPP.momentConst k * (1+2*(b:ℝ)*(n+1))^k := by
  have ht : clock b (n+1) < horizon b n := by linarith [horizon_ge b n]
  have h := count_moment p (wedge_measurable 0 _) (wedge_subset le_rfl ht) k
  rw [Measure.real,wedge_area (clock_nonneg _ _),sub_zero,clock_sq,Nat.cast_succ,
    ENNReal.toReal_ofReal (by positivity),
    show 4*(b:ℝ)*(n+1)/2 = 2*(b:ℝ)*(n+1) by ring] at h
  simpa only [count_wedge] using h

theorem mass_moment (p : Process P A volume) (hT : ExactCoupling b P T) (n k : ℕ) :
    Integrable (fun z => mass A b n z ^ k) T ∧
    (∫ z, mass A b n z ^ k ∂T) ≤ massUpper b k n := by
  letI := hT.1
  let X (z : Sample b × Ω) := ((cloudPrefix A b n z.2).card:ℝ)^k
  let c := ((n:ℝ)*b)^k
  let W (z) := (2:ℝ)^k * (c + X z)
  have hi := prefix_moment p b n k
  obtain ⟨ix,hx⟩ := lift_integral hT.2.2 hi.1
  have hw : Integrable W T := ((integrable_const c).add ix).const_mul _
  have he (z) : mass A b n z ^ k ≤ W z := by
    have h := abs_add_pow_le ((n:ℝ)*b) ((cloudPrefix A b n z.2).card:ℝ) k
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at h
    exact h
  have hm : Integrable (fun z => mass A b n z ^ k) T := by
    refine hw.mono' ((mass_measurable p b n).pow_const k).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (mass_nonneg _ _ _ _) _)]
    exact he z
  refine ⟨hm,(integral_mono hm hw he).trans ?_⟩
  unfold W X
  rw [integral_const_mul,integral_add (integrable_const _) ix,hx,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,massUpper,combine]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hi.2) (by positivity)

end
end FirstBatch.IV.Windows
