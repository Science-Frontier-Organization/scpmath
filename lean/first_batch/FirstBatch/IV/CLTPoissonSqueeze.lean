import FirstBatch.IV.CLTPoissonInteger
import FirstBatch.IV.CLTInterpolated

/-! # IV §4.3. Intervening physical times by monotonicity of the uncentered functional -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {μ v : ℝ} {n k : ℕ}

lemma integer_knot (A : ℕ → Ω → Cloud) (ω : Ω) (μ v : ℝ) (hn : 0 < n) (k : ℕ) :
    integerY A μ v n ω (knot n k) = (F A ω k - μ*k) / Real.sqrt (v*n) := by
  have e : (n:ℝ) * knot n k = k := mul_div_cancel₀ _ (by positivity)
  rw [integerY,meshTime,e,Nat.floor_natCast]

/-- The correction μ/√(vn) accounts for linear drift between observations. -/
lemma cell_squeeze (hc : coherent A ω) (hμ : 0 ≤ μ) (v : ℝ) (hn : 0 < n)
    {i : Fin n} {t : ℝ} (ht : t ∈ Set.Icc (leftTime n i) (rightTime n i)) :
    integerY A μ v n ω (leftTime n i) - μ / Real.sqrt (v*n) ≤ Y A μ v n ω t ∧
      Y A μ v n ω t ≤ integerY A μ v n ω (rightTime n i) + μ / Real.sqrt (v*n) := by
  obtain ⟨hl,hr⟩ := cell_bounds ht
  have h₁ := F_mono hc hl
  have h₂ := F_mono hc hr
  rw [leftTime,rightTime,integer_knot A ω μ v hn,integer_knot A ω μ v hn,Y,
    ← sub_div,← add_div,Nat.cast_add,Nat.cast_one]
  constructor
  · exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)

lemma cell_local (A : ℕ → Ω → Cloud) (hμ : 0 ≤ μ) (hv : 0 < v)
    {f : Trajectory} (hf : ContinuousOn f interval) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ω, coherent A ω → NearOn interval (integerY A μ v n ω) f (ε/3) →
      NearOn interval (Y A μ v n ω) f ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,q⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/3) h₃
  have small : Tendsto (fun n : ℕ => μ / Real.sqrt (v*n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_mul hv.le,div_div] using div_sqrt_limit (μ / Real.sqrt v)
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds h₃),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hε hδ'
  intro ω hc hw t ht
  obtain ⟨i,hi⟩ := covered hn ht
  have hbound (s : ℝ) (hs : s ∈ interval) (hg : dist s t < δ) :
      |integerY A μ v n ω s - f t| < ε/3 + ε/3 := by
    have hp := q s hs t ht hg
    rw [Real.dist_eq] at hp
    exact (abs_sub_le _ (f s) _).trans_lt (add_lt_add (hw _ hs) hp)
  have l := hi.1
  have r := hi.2
  have gap : rightTime n i - leftTime n i < δ := (knot_gap i).trans_lt hδ'
  obtain ⟨a,b,c⟩ := uniform_inside n i
  have hl := hbound _ ⟨a,b.le.trans c⟩ (by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]; linarith)
  have hr := hbound _ ⟨a.trans b.le,c⟩ (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr r)]; linarith)
  obtain ⟨h₁,h₂⟩ := cell_squeeze hc hμ v hn hi
  rw [abs_lt] at hl hr ⊢
  constructor <;> linarith

variable {Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {B : Γ → Trajectory}

theorem Process.natural_limit (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) :
    PathLimit interval atTop (fun _ : ℕ => P) (fun n : ℕ => Y A μ v n) Q B := by
  have hz : P {ω | ¬ coherent A ω} = 0 := ae_iff.mp p.consistent
  apply (p.integer_limit h hB).transfer (fun _ => {ω | ¬ coherent A ω}) (by simp [hz])
  filter_upwards [hB.paths] with z hc
  intro ε he
  refine ⟨ε/3,by positivity,?_⟩
  filter_upwards [cell_local A h.strict.1.le h.strict.2.2 hc he] with n hn
  exact fun ω hω => hn ω (not_not.mp hω)

theorem Process.natural_interpolated (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) :
    PathLimit interval atTop (fun _ : ℕ => P)
      (fun (n : ℕ) ω => interpolate n (Y A μ v n ω)) Q B := by
  apply (p.natural_limit h hB).transfer_all
  filter_upwards [hB.paths] with z hc
  intro ε he
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [interpolate_close hc he] with n hn
  exact fun ω => hn _


end
end FirstBatch.IV.Poisson
