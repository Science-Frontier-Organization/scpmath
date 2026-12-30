import FirstBatch.IV.CLTFourthError
import FirstBatch.IV.CLTFourthLine
import FirstBatch.IV.CLTPoissonWeakJ1

/-! # IV (4.29) and Appendix C.4. Uniform interpolation error in probability -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v T C ε : ℝ}

lemma Fourth.markov {X : Ω → ℝ} (h : Fourth P X C) (he : 0 < ε) :
    P.real {ω | ε ≤ |X ω|} ≤ C / ε^4 := by
  have i := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
    show 0 ≤ |X ω|^4 by positivity) h.integrable (ε^4)
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (i.trans h.bound)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact measureReal_mono (fun _ hω => pow_le_pow_left₀ he.le hω _)

omit [IsProbabilityMeasure P] in
lemma Process.largeStep_measurable (p : Process P A volume) (μ v T ε : ℝ) :
    NullMeasurableSet (largeStep A μ v T ε) P := by
  apply NullMeasurableSet.iUnion
  intro i
  have h : AEMeasurable (unitDelta A μ v T i) P :=
    (p.Y_coord ..).sub (p.Y_coord ..)
  exact h.abs.nullMeasurableSet_preimage measurableSet_Ici

lemma OnIntegers.maximal (h : OnIntegers P A μ C) (hC : 0 ≤ C) (hv : 0 < v)
    (hT : 1 ≤ T) (he : 0 < ε) :
    P.real (largeStep A μ v T ε) ≤ (2*C/v^2/ε^4)/T := by
  have hp := zero_lt_one.trans_le hT
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin ⌈T⌉₊, C/v^2/T^2/ε^4 := sum_le_sum fun i _ => (h.unit hv hp i).markov he
    _ = (⌈T⌉₊:ℝ) * (C/v^2/T^2/ε^4) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (2*T) * (C/v^2/T^2/ε^4) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hp.le]) (by positivity)
    _ = _ := by field_simp; ring

lemma large_open (ε : ℝ) : J1Open {f | ∃ t ∈ Grid.interval, ε < |f t|} := by
  rintro f ⟨t,ht,ha⟩
  refine ⟨|f t|-ε,sub_pos.mpr ha,?_⟩
  intro g e h₀ h₁ _ h
  refine ⟨e t,iso_mem h₀ h₁ ht,?_⟩
  have h' : |f t-g (e t)| < |f t|-ε := h.symm t ht
  linarith [abs_sub_abs_le_abs_sub (f t) (g (e t))]

lemma subtract_continuous {f g : Trajectory} (hf : CadlagOnUnit f) (hg : Continuous g) :
    CadlagOnUnit (fun t => f t-g t) := by
  constructor
  · exact fun t ht => (hf.1 t ht).sub hg.continuousWithinAt
  · intro t ht
    obtain ⟨z,hz⟩ := hf.2 t ht
    exact ⟨_,hz.sub ((hg.tendsto t).mono_left nhdsWithin_le_nhds)⟩

omit [IsProbabilityMeasure P] in
lemma Process.largeGap_measurable (p : Process P A volume) (μ v ε : ℝ) (hT : 0 < T) :
    NullMeasurableSet (largeGap A μ v T ε) P := by
  let X := fun ω t => Y A μ v T ω t - lineY A μ v T ω t
  have hc : ∀ᵐ ω ∂P, CadlagOnUnit (X ω) :=
    p.consistent.mono fun ω hω => subtract_continuous (Y_cadlag hω hT.le μ v)
      (continuous_lineY ..)
  exact J1_event hc (fun t _ => (p.Y_coord μ v T t).sub (p.lineY_coord μ v T t)) (large_open ε)

/-- The union bound on all grid steps is uniform in the real horizon. -/
theorem Process.maximal_increment (p : Process P A volume) (g : Absolute μ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > 0, ∀ T ≥ 1,
      P.real (largeStep A μ v T ε) ≤ (K/ε^4)/T := by
  obtain ⟨C,hC,h⟩ := p.integer_fourth g
  exact ⟨2*C/v^2,by positivity,fun _ he _ hT => h.maximal hC g.strict.2.2 hT he⟩

lemma drift_vanishes (μ : ℝ) (hv : 0 < v) :
    Tendsto (fun T : ℝ => μ/Real.sqrt (v*T)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (sqrt_tends_infty.comp (tendsto_id.const_mul_atTop hv))

/-- The probability that the uniform interpolation error exceeds epsilon
tends to zero. The event is measurable in the completion by the càdlàg
argument above. -/
theorem Process.uniform_interpolation (p : Process P A volume) (g : Absolute μ v)
    (he : 0 < ε) :
    (∀ T > 0, NullMeasurableSet (largeGap A μ v T ε) P) ∧
    Tendsto (fun T => P (largeGap A μ v T ε)) atTop (𝓝 0) := by
  refine ⟨fun _ hT => p.largeGap_measurable μ v ε hT,?_⟩
  obtain ⟨K,_,hK⟩ := p.maximal_increment g
  have hu : Tendsto (fun T : ℝ => ENNReal.ofReal ((K/(ε/2)^4)/T)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop (a := K/(ε/2)^4) (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => zero_le _
  · filter_upwards [eventually_ge_atTop 1,
      (drift_vanishes μ g.strict.2.2).eventually (gt_mem_nhds (half_pos he))] with T hT hd
    have h : largeGap A μ v T ε ≤ᵐ[P] largeStep A μ v T (ε/2) :=
      p.consistent.mono fun _ hc => largeGap_imp hc g.strict.2.2 (zero_lt_one.trans_le hT) hd.le
    refine (measure_mono_ae h).trans ?_
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hK _ (half_pos he) T hT)


end
end FirstBatch.IV.Poisson
