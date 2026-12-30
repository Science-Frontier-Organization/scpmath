import FirstBatch.IV.PPPTiltVoid
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiating the tilted mean by an integrable exponential envelope -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {a s u v n : ℝ}

lemma ratio_deriv (a u s : ℝ) (hs : 0 < 1+s) :
    HasDerivAt (fun x => ratio a x u) (ratio a s u * (u/(1+s) - a)) s := by
  have h := ((((hasDerivAt_id' s).const_add 1).log hs.ne').const_mul u).sub
    ((hasDerivAt_id' s).mul_const a)
  simpa only [ratio,one_mul,mul_one_div] using h.exp

lemma ratio_bound (ha : 0 ≤ a) (hu : 0 ≤ u) (hun : u ≤ n) (hv : 0 ≤ v)
    (hvn : v ≤ n * Real.log 2) (hs : -(1/2) < s) (hs' : s < 2) :
    ‖ratio a s u * ((u/(1+s) - a)*v)‖ ≤ exp (n*(4+Real.log 2)) * exp (2*a) := by
  have hn := hu.trans hun
  have hp : 0 < 1+s := by linarith
  have hx : ratio a s u ≤ exp (2*n+a) := by
    apply exp_le_exp.mpr
    have hlog : Real.log (1+s) ≤ 2 := by linarith [log_le_sub_one_of_pos hp]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hu,hun,
      mul_le_mul_of_nonneg_right (by linarith : -1 ≤ s) ha]
  have hy : |u/(1+s)-a| ≤ exp (2*n+a) := by
    refine le_trans ?_ (show 2*n+a ≤ exp (2*n+a) by linarith [add_one_le_exp (2*n+a)])
    have hu' : u/(1+s) ≤ 2*n := (div_le_iff₀ hp).mpr (by nlinarith)
    rw [abs_le]
    constructor <;> linarith [div_nonneg hu hp.le]
  have hz : v ≤ exp (n*Real.log 2) :=
    (show v ≤ exp v by linarith [add_one_le_exp v]).trans (exp_le_exp.mpr hvn)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < ratio a s u from exp_pos _),
    abs_mul,abs_of_nonneg hv]
  refine (mul_le_mul hx (mul_le_mul hy hz hv (exp_pos _).le)
    (mul_nonneg (abs_nonneg _) hv) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud}

def score (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) :=
  M A T ω / (1+s) - volume.real (strip T)
def integrand (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) := L A T s ω * F A ω T
def differentiated (A : ℕ → Ω → Cloud) (T s : ℝ) (ω : Ω) :=
  L A T s ω * (score A T s ω * F A ω T)
def envelope (A : ℕ → Ω → Cloud) (T : ℝ) (ω : Ω) :=
  exp ((countIn (wedge 0 T) (A (level T) ω):ℝ)*(4+Real.log 2)) * exp (2*volume.real (strip T))
def mean (P : Measure Ω) (A : ℕ → Ω → Cloud) (T s : ℝ) := m (tilted P A T s) A T

omit [MeasurableSpace Ω] in
lemma integrand_deriv (A : ℕ → Ω → Cloud) (T : ℝ) (ω : Ω) (hs : 0 < 1+s) :
    HasDerivAt (fun x => integrand A T x ω) (differentiated A T s ω) s := by
  simpa only [integrand,differentiated,L,score,mul_assoc] using
    (ratio_deriv (volume.real (strip T)) (M A T ω) s hs).mul_const (F A ω T)

omit [MeasurableSpace Ω] in
lemma differentiated_bound (A : ℕ → Ω → Cloud) (T : ℝ) (ω : Ω)
    (hs : -(1/2) < s) (hs' : s < 2) : ‖differentiated A T s ω‖ ≤ envelope A T ω := by
  have hn : M A T ω ≤ (countIn (wedge 0 T) (A (level T) ω):ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card (fun p hp => ?_)
    obtain ⟨h₀,h₁,h₂,h₃,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h₀,h₁.le,h₂,h₃.le⟩
  refine ratio_bound measureReal_nonneg (M_nonneg _ _ _) hn (F_nonneg _ _ _) ?_ hs hs'
  rw [count_wedge]
  exact logPacks_le pairwiseFit _

lemma envelope_integrable (h : Process P A volume) (T : ℝ) : Integrable (envelope A T) P :=
  (h.count_exp_integrable intensity_volume (wedge_measurable 0 T) (wedge_subset le_rfl (level_lt T))
    (4+Real.log 2)).mul_const _

lemma mean_integral (h : Process P A volume) (T s : ℝ) :
    mean P A T s = ∫ ω, integrand A T s ω ∂P :=
  weighted_integral (L_measurable h T s) (L_nonneg _ _ _) _

lemma tilted_F_L₂ (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    MemLp (fun ω => F A ω T) 2 (tilted P A T s) := by
  haveI := tilted_prob h T hs
  exact F_L₂ (tilted_process h T hs) (intensity_ok T hs') T

lemma integrand_integrable (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Integrable (integrand A T s) P := by
  haveI := tilted_prob h T hs
  exact (weighted_integrable (L_measurable h T s) (L_nonneg _ _ _) (fun ω => F A ω T)).mp
    ((tilted_F_L₂ h T hs hs').integrable (by norm_num))

theorem mean_deriv (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (mean P A T) (∫ ω, score A T s ω * F A ω T ∂tilted P A T s) s := by
  have hm := (F_L₂ h intensity_volume T).aestronglyMeasurable
  have hm' (x : ℝ) : AEStronglyMeasurable (integrand A T x) P :=
    (L_measurable h T x).aestronglyMeasurable.mul hm
  have hsc : Measurable (score A T s) :=
    ((M_measurable h intensity_volume T).div_const _).sub_const _
  have hd : AEStronglyMeasurable (differentiated A T s) P :=
    (L_measurable h T s).aestronglyMeasurable.mul (hsc.aestronglyMeasurable.mul hm)
  have hb (x : ℝ) (hx : x ∈ Metric.ball s (1/2)) : -(1/2) < x ∧ x < 2 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    constructor <;> linarith
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show (0:ℝ) < 1/2 by norm_num) (Eventually.of_forall hm') (integrand_integrable h T hs hs')
    hd (ae_of_all _ fun ω x hx => differentiated_bound A T ω (hb x hx).1 (hb x hx).2)
    (envelope_integrable h T) (ae_of_all _ fun ω x hx => integrand_deriv A T ω
      (by linarith [(hb x hx).1]))
  rw [show mean P A T = (fun x => ∫ ω, integrand A T x ω ∂P) from funext (mean_integral h T),
    tilted,weighted_integral (L_measurable h T s) (L_nonneg _ _ _)]
  exact hh.2

end
end FirstBatch.IV.Poisson.AddOne
