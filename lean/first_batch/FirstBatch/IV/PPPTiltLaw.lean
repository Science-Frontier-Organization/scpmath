import FirstBatch.IV.PPPAddCov

/-! # A local change of intensity on the strip, equation (3.42) -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal NNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Ω → Finset E} {ν : Measure E} {W D : Set E} {s : ℝ}

/-- A generic tilt on a finite intensity window. -/
def ratio (a s n : ℝ) := exp (n*Real.log (1+s) - s*a)

lemma Window.ratio_integral (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W)
    (a : ℝ) (hs : 0 ≤ s) :
    Integrable (fun ω => ratio a s (count X D ω)) P ∧
      (∫ ω, ratio a s (count X D ω) ∂P) = exp (s * (ν.real D - a)) := by
  have mf := (h.measurable mD hD).aemeasurable (μ := P)
  have mg := measurable_of_countable (fun n : ℕ => exp (n*Real.log (1+s)))
  have hi : Integrable (fun ω => exp (count X D ω * Real.log (1+s))) P := by
    apply (integrable_map_measure mg.aestronglyMeasurable mf).mp
    rw [h.poisson mD hD]
    exact (PPP.poisson_mgf _ _).1
  have he : (∫ ω, exp (count X D ω * Real.log (1+s)) ∂P) = exp (s*ν.real D) := by
    unfold count
    rw [← integral_map mf mg.aestronglyMeasurable,h.poisson mD hD,(PPP.poisson_mgf _ _).2,
      ENNReal.coe_toNNReal_eq_toReal,Real.exp_log (by positivity),add_sub_cancel_left,mul_comm]
    rfl
  simp_rw [ratio,exp_sub]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he,← exp_sub,mul_sub]

def intensity (T s : ℝ) : Measure Plane := volume + ENNReal.ofReal s • volume.restrict (strip T)

theorem intensity_ok (T : ℝ) (hs : s ≤ 1) : Intensity (intensity T s) := by
  refine ⟨Measure.le_iff.mpr fun B _ => ?_,Measure.le_iff.mpr fun B _ => ?_⟩
  · rw [intensity,Measure.add_apply]
    exact le_add_of_nonneg_right (zero_le _)
  · rw [intensity,Measure.add_apply,two_smul,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    refine add_le_add le_rfl ?_
    have h₁ : ENNReal.ofReal s ≤ 1 := (ENNReal.ofReal_le_ofReal hs).trans_eq ENNReal.ofReal_one
    exact (mul_le_of_le_one_left (zero_le _) h₁).trans (Measure.restrict_le_self B)

lemma intensity_real (T : ℝ) (hs : 0 ≤ s) {B : Set Plane} (mB : MeasurableSet B)
    (fB : volume B ≠ ⊤) :
    (intensity T s).real B = volume.real B + s * volume.real (B ∩ strip T) := by
  have hf : volume (B ∩ strip T) ≠ ⊤ :=
    ne_top_of_le_ne_top fB (measure_mono Set.inter_subset_left)
  rw [Measure.real,intensity,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply mB,ENNReal.toReal_add fB (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hs]
  rfl

lemma intensity_strip (T : ℝ) (hs : 0 ≤ s) :
    (intensity T s).real (strip T) = (1+s) * volume.real (strip T) := by
  rw [intensity_real T hs (strip_measurable T) (strip_finite T),Set.inter_self,add_mul,one_mul]

lemma intensity_restrict (T : ℝ) (hs : 0 ≤ s) :
    (intensity T s).restrict (strip T) = ENNReal.ofReal (1+s) • volume.restrict (strip T) := by
  rw [intensity,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_restrict (strip_measurable T),
    Set.inter_self,ENNReal.ofReal_add zero_le_one hs,add_smul,ENNReal.ofReal_one,one_smul]

lemma intensity_zero (T : ℝ) : intensity T 0 = volume := by simp [intensity]

variable {A : ℕ → Ω → Cloud}

def L (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) := ratio (volume.real (strip T)) s (M A T ω)
def tilted (P : Measure Ω) (A : ℕ → Ω → Cloud) (T s : ℝ) := weighted P (L A T s)

omit [MeasurableSpace Ω] in
lemma L_pos (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) : 0 < L A T s ω := exp_pos _

omit [MeasurableSpace Ω] in
lemma L_nonneg (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) : 0 ≤ L A T s ω := (L_pos _ _ _ _).le

omit [MeasurableSpace Ω] in
theorem eq342 (A : ℕ → Ω → Cloud) (T : ℝ) (hs : 0 ≤ s) (ω : Ω) :
    L A T s ω = (1+s) ^ countIn (strip T) (A (level T) ω) * exp (-s * volume.real (strip T)) := by
  rw [L,ratio,sub_eq_add_neg,exp_add,neg_mul,M,count,exp_nat_mul,exp_log (by positivity)]
  rfl

lemma tilted_ac (P : Measure Ω) (A : ℕ → Ω → Cloud) (T s : ℝ) : tilted P A T s ≪ P :=
  withDensity_absolutelyContinuous _ _

lemma tilted_zero (P : Measure Ω) (A : ℕ → Ω → Cloud) (T : ℝ) : tilted P A T 0 = P := by
  simp [tilted,weighted,L,ratio]

variable [IsProbabilityMeasure P]

lemma L_measurable (h : Process P A volume) (T s : ℝ) : Measurable (L A T s) :=
  (((M_measurable h intensity_volume T).mul_const (Real.log (1+s))).sub_const _).exp

theorem L_mean (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) :
    Integrable (L A T s) P ∧ (∫ ω, L A T s ω ∂P) = 1 := by
  have hh := (planar h intensity_volume _).ratio_integral (strip_measurable T) (strip_subset T)
    (volume.real (strip T)) hs
  rw [sub_self,mul_zero,exp_zero] at hh
  exact hh

theorem tilted_prob (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) :
    IsProbabilityMeasure (tilted P A T s) where
  measure_univ := by
    rw [tilted,weighted_apply (L_nonneg _ _ _) (L_mean h T hs).1 MeasurableSet.univ,
      setIntegral_univ,(L_mean h T hs).2,ENNReal.ofReal_one]

end
end FirstBatch.IV.Poisson.AddOne
