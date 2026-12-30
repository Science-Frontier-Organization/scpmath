import FirstBatch.IV.CLTPoissonSqueeze

/-! # IV §4.3. Deterministic rescaling for all real horizons -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


def horizonClock (T t : ℝ) := T * t / (⌈T⌉₊:ℝ)
def horizonScale (T : ℝ) := Real.sqrt ((⌈T⌉₊:ℝ) / T)

lemma horizonScale_limit : Tendsto horizonScale atTop (𝓝 1) := by
  simpa only [Real.sqrt_one] using (tendsto_nat_ceil_div_atTop (R := ℝ)).sqrt

lemma horizonClock_maps {T : ℝ} (hT : 0 < T) : Set.MapsTo (horizonClock T) interval interval := by
  have hn := hT.trans_le (Nat.le_ceil T)
  intro t ht
  unfold horizonClock
  exact ⟨div_nonneg (mul_nonneg hT.le ht.1) hn.le, (div_le_one hn).mpr
    ((mul_le_of_le_one_right hT.le ht.2).trans (Nat.le_ceil T))⟩

lemma horizonClock_limit : TendstoUniformlyOn horizonClock id atTop interval := by
  have hr : Tendsto (fun T : ℝ => T / (⌈T⌉₊ : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using
      (tendsto_nat_ceil_div_atTop (R := ℝ)).inv₀ (by norm_num : (1:ℝ) ≠ 0)
  rw [uniform_iff_near]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hr ε hε] with T h
  intro t ht
  have he : horizonClock T t - id t = (T/(⌈T⌉₊:ℝ)-1)*t := by unfold horizonClock; simp; ring
  rw [he,abs_mul,abs_of_nonneg ht.1]
  rw [Real.dist_eq] at h
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt h

variable {Ω Γ : Type*} {A : ℕ → Ω → Cloud} {μ v T : ℝ}

lemma horizon_identity (A : ℕ → Ω → Cloud) (μ : ℝ) (hv : 0 < v) (hT : 0 < T)
    (ω : Ω) (t : ℝ) :
    Y A μ v T ω t = horizonScale T * Y A μ v ⌈T⌉₊ ω (horizonClock T t) := by
  have hn := hT.trans_le (Nat.le_ceil T)
  have e : (⌈T⌉₊:ℝ) * horizonClock T t = T*t := mul_div_cancel₀ _ hn.ne'
  unfold Y horizonScale
  rw [e,Real.sqrt_div hn.le,Real.sqrt_mul hv.le,Real.sqrt_mul hv.le]
  field_simp
  ring

/-- Interpolate at physical times k, then truncate at T. For the last
fractional cell the upper endpoint is at ⌈T⌉. -/
def lineY (A : ℕ → Ω → Cloud) (μ v T : ℝ) (ω : Ω) : Trajectory := fun t =>
  horizonScale T * interpolate ⌈T⌉₊ (Y A μ v ⌈T⌉₊ ω) (horizonClock T t)

lemma continuous_lineY (A : ℕ → Ω → Cloud) (μ v T : ℝ) (ω : Ω) :
    Continuous (lineY A μ v T ω) :=
  continuous_const.mul ((continuous_interpolate ..).comp (by unfold horizonClock; fun_prop))

lemma horizon_knot (hT : 0 < T) (k : ℕ) :
    horizonClock T ((k:ℝ)/T) = knot ⌈T⌉₊ k := by
  rw [horizonClock,mul_div_cancel₀ _ hT.ne',knot]

lemma lineY_knot (A : ℕ → Ω → Cloud) (μ : ℝ) (hv : 0 < v) (hT : 0 < T)
    (ω : Ω) {k : ℕ} (hk : k ≤ ⌈T⌉₊) :
    lineY A μ v T ω ((k:ℝ)/T) = Y A μ v T ω ((k:ℝ)/T) := by
  have hn : 0 < ⌈T⌉₊ := by exact_mod_cast hT.trans_le (Nat.le_ceil T)
  rw [horizon_identity A μ hv hT,lineY,horizon_knot hT,interpolate_knot hn _ hk]

lemma lineY_cell (A : ℕ → Ω → Cloud) (μ : ℝ) (hv : 0 < v) (hT : 0 < T)
    (ω : Ω) {k : ℕ} (hk : k < ⌈T⌉₊) {t : ℝ} (hl : (k:ℝ) ≤ T*t) (hr : T*t ≤ k+1) :
    lineY A μ v T ω t =
      (1-(T*t-k))*Y A μ v T ω ((k:ℝ)/T) + (T*t-k)*Y A μ v T ω (↑(k+1:ℕ)/T) := by
  let i : Fin ⌈T⌉₊ := ⟨k,hk⟩
  have hn := hT.trans_le (Nat.le_ceil T)
  have hu : horizonClock T t ∈ Set.Icc (leftTime _ i) (rightTime _ i) := by
    unfold leftTime rightTime knot horizonClock
    exact ⟨div_le_div_of_nonneg_right hl hn.le,
      div_le_div_of_nonneg_right (by simpa [i] using hr) hn.le⟩
  rw [lineY,interpolate_cell _ hu,show (⌈T⌉₊:ℝ) * horizonClock T t = T*t from
    mul_div_cancel₀ _ hn.ne',horizon_identity A μ hv hT,horizon_identity A μ hv hT,
    horizon_knot hT,horizon_knot hT]
  simp only [leftTime,rightTime,i]
  ring

variable [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : Γ → Trajectory}

theorem horizon_transfer {X : ℕ → Ω → Trajectory} {Z : ℝ → Ω → Trajectory}
    (h : PathLimit interval atTop (fun _ : ℕ => P) X Q B)
    (hb : ∀ᵐ ω ∂Q, ContinuousOn (B ω) interval)
    (he : ∀ T > 0, ∀ ω t, Z T ω t = horizonScale T * X ⌈T⌉₊ ω (horizonClock T t)) :
    PathLimit interval atTop (fun _ : ℝ => P) Z Q B := by
  have h' := h.reindex (u := fun T : ℝ => ⌈T⌉₊) tendsto_nat_ceil_atTop
  apply h'.transfer_all
  filter_upwards [hb] with ω hc
  intro ε hε
  obtain ⟨δ,hδ,hq⟩ := time_change_local hc horizonScale_limit horizonClock_limit
    (Set.mapsTo_id _) ((eventually_gt_atTop 0).mono fun _ hT => horizonClock_maps hT) hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hq,eventually_gt_atTop 0] with T ht hT
  intro z hz t h
  rw [he T hT z t]
  simpa using ht _ hz t h

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Uniform-open convergence of the original real-horizon path. -/
theorem Process.path_limit (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    PathLimit interval atTop (fun _ : ℝ => P) (Y A μ v) Q B :=
  horizon_transfer (p.natural_limit h hB) hB.paths fun _ hp => horizon_identity A μ h.strict.2.2 hp

/-- Equation (4.2), for every real T tending to infinity. -/
theorem Process.interpolation_limit (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    PathLimit interval atTop (fun _ : ℝ => P) (lineY A μ v) Q B :=
  horizon_transfer (p.natural_interpolated h hB) hB.paths fun _ _ _ _ => rfl

theorem Process.j1_limit (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    J1Limit atTop P (Y A μ v) Q B := by
  refine path_to_j1 (p.path_limit h hB) ?_ hB.paths
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact p.consistent.mono fun _ hc => Y_cadlag hc hT μ v


end
end FirstBatch.IV.Poisson
