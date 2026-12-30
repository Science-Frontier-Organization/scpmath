import FirstBatch.IV.PPPAddPoint
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The two uniform add-one lower bounds, equation (3.35) -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal
noncomputable section

def C₀ : ℝ := 258 + (1/2)*Real.log 2
def C₁ : ℝ := 258 + Real.log 2
def d₀ := g C₀
def d₁ := g C₁

lemma d₀_pos : 0 < d₀ := g_pos _
lemma d₁_pos : 0 < d₁ := g_pos _

/-- A supporting affine function of the softplus, obtained by convexity of exp. -/
theorem tangent (q x : ℝ) :
    g q + (exp (-q) / (1 + exp (-q))) * (q-x) ≤ g x := by
  let a := exp (-q) / (1 + exp (-q))
  let b := (1 + exp (-q))⁻¹
  have hab : a + b = 1 := by
    dsimp [a,b]
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (q-x)) (Set.mem_univ (0:ℝ))
    (show 0 ≤ a by unfold a; positivity) (show 0 ≤ b by unfold b; positivity) hab
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,smul_eq_mul,smul_eq_mul,exp_zero,mul_one] at h
  rw [← Real.exp_le_exp,exp_add,g,g,exp_log (by positivity),exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1+exp (-q))).trans_eq ?_
  change (1 + exp (-q)) * (exp (-q) / (1 + exp (-q)) * exp (q-x) + (1 + exp (-q))⁻¹) = _
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity),mul_inv_cancel₀ (by positivity),
    ← exp_add,show -q + (q-x) = -x by ring,add_comm]

theorem g_convex : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let q := a*x + b*y
  have h₁ := mul_le_mul_of_nonneg_left (tangent q x) ha
  have h₂ := mul_le_mul_of_nonneg_left (tangent q y) hb
  apply le_trans _ (add_le_add h₁ h₂)
  change g q ≤ _
  have he : a*(q-x)+b*(q-y)=0 := by
    calc
      _ = (a+b)*q - q := by dsimp [q]; ring
      _ = _ := by rw [hab,one_mul,sub_self]
  linarith only [congrArg (fun u => u*g q) hab,
    congrArg (fun u => exp (-q)/(1+exp (-q))*u) he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {T : ℝ} {z : Plane}

lemma q_moment (h : Process P A ρ) (hr : Intensity ρ) (hz : z ∈ strip T) :
    Integrable (fun ω => Q T z (A (level T) ω)) P ∧
    (∫ ω, Q T z (A (level T) ω) ∂P) ≤ 258 + ρ.real (wedge z.1 z.2) * Real.log 2 := by
  have hxy := hz.2.1.le
  have hx := hz.1.le
  have hy := hx.trans hxy
  have ht := hz.2.2.1.le
  have h₁ := h.integrable_defect hr hy ht
  have h₂ := h.integrable_defect hr hx hxy
  have h₃ : Integrable (fun ω => logZ A ω z.1 z.2) P := by
    simpa using h.logZ_integrable_pow hr hx z.2 1
  have he := Q_decomposition h hz
  have h₄ : Integrable (fun ω => defect A ω 0 z.2 T + defect A ω 0 z.1 z.2) P := h₁.add h₂
  refine ⟨(h₄.add h₃).congr (Filter.EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae he,integral_add h₄ h₃,integral_add h₁ h₂]
  apply add_le_add
  · linarith [h.defect_mean_le hr hy ht,h.defect_mean_le hr hx hxy]
  · obtain ⟨hi,hm⟩ := h.count_mean hr (wedge_measurable z.1 z.2)
      (wedge_subset hx (level_lt z.2))
    rw [← hm,← integral_mul_const]
    refine integral_mono h₃ (hi.mul_const _) ?_
    intro ω
    dsimp
    rw [count_wedge]
    exact logPacks_le pairwiseFit _

lemma triangle_short (hz : z ∈ strip T) :
    volume.real (wedge z.1 z.2) ≤ 1/2 := by
  rw [Measure.real,wedge_area hz.2.1.le,ENNReal.toReal_ofReal (by positivity)]
  have h₁ := hz.2.2.2
  have h₂ := sub_nonneg.mpr hz.2.1.le
  nlinarith

lemma triangle_double (hr : Intensity ρ) (hz : z ∈ strip T) :
    ρ.real (wedge z.1 z.2) ≤ 1 := by
  have he := hr.2 (wedge z.1 z.2)
  rw [two_smul,Measure.add_apply] at he
  have hf : volume (wedge z.1 z.2) ≠ ⊤ := by rw [wedge_area hz.2.1.le]; finiteness
  have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) he
  rw [ENNReal.toReal_add hf hf] at hk
  unfold Measure.real
  have h₁ := triangle_short hz
  unfold Measure.real at h₁
  linarith

lemma gain_integrable (h : Process P A ρ) (hr : Intensity ρ) (hz : z ∈ strip T) :
    Integrable (fun ω => gain T z (A (level T) ω)) P := by
  have hq := (q_moment h hr hz).1
  have hm : AEMeasurable (fun ω => g (Q T z (A (level T) ω))) P :=
    (aemeasurable_const.add hq.aemeasurable.neg.exp).log
  refine (integrable_const (Real.log 2)).mono'
    (hm.congr (Filter.EventuallyEq.symm (eq332_ae h hz (level T)))).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (gain_nonneg hz _)]
    exact gain_le hz _

theorem gain_jensen (h : Process P A ρ) (hr : Intensity ρ) (hz : z ∈ strip T) :
    g (∫ ω, Q T z (A (level T) ω) ∂P) ≤ ∫ ω, gain T z (A (level T) ω) ∂P := by
  let q := ∫ ω, Q T z (A (level T) ω) ∂P
  let a := exp (-q)/(1+exp (-q))
  have hi : Integrable (fun ω => q - Q T z (A (level T) ω)) P :=
    (integrable_const q).sub (q_moment h hr hz).1
  have hm : ∀ᵐ ω ∂P, g q + a * (q - Q T z (A (level T) ω)) ≤ gain T z (A (level T) ω) := by
    filter_upwards [eq332_ae h hz (level T)] with ω he
    rw [he]
    exact tangent _ _
  refine le_trans ?_ (integral_mono_ae ((integrable_const (g q)).add (hi.const_mul a))
    (gain_integrable h hr hz) hm)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (g q)) (hi.const_mul a),integral_const_mul,
    integral_sub (integrable_const q) (q_moment h hr hz).1]
  simp [q]

theorem eq335 (h : Process P A volume) (hz : z ∈ strip T) :
    d₀ ≤ ∫ ω, gain T z (A (level T) ω) ∂P := by
  refine le_trans (g_anti ?_) (gain_jensen h intensity_volume hz)
  exact (q_moment h intensity_volume hz).2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (triangle_short hz) (Real.log_nonneg (by norm_num))))

theorem uniform_gain (h : Process P A ρ) (hr : Intensity ρ) (hz : z ∈ strip T) :
    d₁ ≤ ∫ ω, gain T z (A (level T) ω) ∂P := by
  refine le_trans (g_anti ?_) (gain_jensen h hr hz)
  refine (q_moment h hr hz).2.trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) (triangle_double hr hz)

end
end FirstBatch.IV.Poisson.AddOne
