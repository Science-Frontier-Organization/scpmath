import FirstBatch.IV.Inversion
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Stability of the passage process at continuous paths

No independence is imposed between a path and its inverse clock. The uniform
neighbourhood estimate also permits the driving history to vary with scale.
-/

open Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

def NearOn (S : Set ℝ) (f g : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ t ∈ S, |f t - g t| < δ

lemma NearOn.mono {S : Set ℝ} {f g : ℝ → ℝ} {δ η : ℝ}
    (h : NearOn S f g δ) (he : δ ≤ η) : NearOn S f g η :=
  fun t ht => (h t ht).trans_le he

lemma NearOn.symm {S : Set ℝ} {f g : ℝ → ℝ} {δ : ℝ}
    (h : NearOn S f g δ) : NearOn S g f δ :=
  fun t ht => by rw [abs_sub_comm]; exact h t ht

lemma NearOn.trans {S : Set ℝ} {f g h : ℝ → ℝ} {δ η : ℝ}
    (h₁ : NearOn S f g δ) (h₂ : NearOn S g h η) :
    NearOn S f h (δ + η) :=
  fun t ht => (abs_sub_le _ (g t) _).trans_lt (add_lt_add (h₁ t ht) (h₂ t ht))

lemma uniform_iff_near {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    {S : Set ℝ} {f : ℝ → ℝ} :
    TendstoUniformlyOn F f l S ↔ ∀ ε > 0, ∀ᶠ i in l, NearOn S (F i) f ε := by
  simp only [Metric.tendstoUniformlyOn_iff, NearOn, Real.dist_eq, abs_sub_comm]

lemma sqrt_tends_infty : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [eventually_gt_atTop (x^2)] with y hy
  exact (Real.lt_sqrt_of_sq_lt hy).le

variable {b : ℕ} (hb : 0 < b) {μ σ : ℝ}

lemma inverse_control (hμ : 0 < μ) (hσ : 0 < σ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ U : History b,
      (∀ s ∈ Set.Icc 0 2, |forward U μ σ a s| ≤ M) →
      ∀ u ∈ Set.Icc 0 1,
        invClock U hb μ a u ∈ Set.Icc 0 2 ∧ |invClock U hb μ a u - u| < δ ∧
        |(L U (passage U hb (μ*a*u)) - μ*a*u) / (σ * Real.sqrt a)| < δ := by
  have h₁ : Tendsto (fun a => μ * Real.sqrt a / σ) atTop atTop :=
    (sqrt_tends_infty.const_mul_atTop hμ).atTop_div_const hσ
  have h₂ : Tendsto (fun a => Real.log (1 + b) / (σ * Real.sqrt a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sqrt_tends_infty.const_mul_atTop hσ)
  filter_upwards [eventually_gt_atTop 0, h₁.eventually (eventually_gt_atTop M),
    h₁.eventually (eventually_gt_atTop ((δ+M)/δ)),
    h₂.eventually (gt_mem_nhds hδ)] with a ha hs hs' ho U hU u hu
  have ht := Real.sqrt_pos.mpr ha
  have h₃ : -(μ*a) / (σ * Real.sqrt a) = -(μ * Real.sqrt a / σ) := by
    field_simp
    nlinarith [congrArg (fun x => μ*x) (Real.sq_sqrt ha.le)]
  have hu₀ : 0 ≤ μ*a*u := mul_nonneg (by positivity) hu.1
  have hr : invClock U hb μ a u ∈ Set.Icc 0 2 := by
    refine ⟨by unfold invClock; positivity, invClock_le_two U hb ha hμ hσ hu.2 ?_⟩
    rw [h₃]
    exact (neg_lt_neg hs).trans_le (neg_le_of_abs_le (hU 2 (by simp)))
  have he : |(L U (passage U hb (μ*a*u)) - μ*a*u) / (σ * Real.sqrt a)| < δ := by
    obtain ⟨hp,hq⟩ := overshoot U hb hu₀
    rw [abs_of_pos (div_pos hp (by positivity))]
    exact (div_le_div_of_nonneg_right hq (by positivity)).trans_lt ho
  refine ⟨hr, ?_, he⟩
  apply lt_of_mul_lt_mul_left _ (le_trans hM hs.le)
  rw [← abs_of_pos (lt_of_le_of_lt hM hs), ← abs_mul, invClock_identity U hb ha hσ]
  rw [abs_of_pos (lt_of_le_of_lt hM hs)]
  exact (abs_sub _ _).trans_lt ((add_lt_add_of_lt_of_le he (hU _ hr)).trans
    ((div_lt_iff₀ hδ).mp hs'))

private lemma arrival_estimate {u r z w v t M ε : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 2)
    (hM : 0 < M) (hb : |v| ≤ M) (hr' : |r-u| < ε/(2*M))
    (hz : |z| < ε/8) (hw : |w-t| < ε/8) (ht : |t-v| < ε/8) :
    |(r+u)/2 * (z-w) - (-u*v)| < ε := by
  have h₁ : |z - (w - v)| < 3*ε/8 :=
    (abs_sub _ _).trans_lt (by linarith [abs_sub_le w t v])
  have h₂ : |(r+u)/2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2, hr.1, hr.2]
  have h₃ : |(r-u)/2 * v| < ε/4 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ |r-u|/2)).trans_lt
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*M)).mp hr']
  rw [show (r+u)/2 * (z-w) - (-u*v) =
    (r+u)/2 * (z - (w-v)) - (r-u)/2 * v by ring]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul]
  have h₄ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (z - (w - v)))
  linarith

def inverseLimit (B : ℝ → ℝ) (u : ℝ) := -u * B u

/-- Uniform local stability for the functional inverse. The tolerance and
the minimum scale depend only on the target continuous path and parameters. -/
theorem inverse_local (hμ : 0 < μ) (hσ : 0 < σ) {B : ℝ → ℝ}
    (hB : ContinuousOn B (Set.Icc 0 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ a : ℝ in atTop, ∀ U : History b,
      NearOn (Set.Icc 0 2) (forward U μ σ a) B δ →
      NearOn (Set.Icc 0 1) (arrival U hb μ σ a) (inverseLimit B) ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  simp only [Real.norm_eq_abs] at hM
  have hM₀ := (abs_nonneg _).trans (hM 0 (by simp))
  obtain ⟨η,hη,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hB) (ε/8) (by positivity)
  let d := min η (min (ε/8) (ε/(2*(M+1))))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min 1 (ε/8), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    inverse_control hb hμ hσ (show 0 ≤ M+1 by linarith) hd] with a ha h U hU
  have hu : ∀ s ∈ Set.Icc 0 2, |forward U μ σ a s| ≤ M+1 := by
    intro s hs
    have hw := (hU s hs).trans_le (min_le_left _ _)
    linarith [hM s hs, abs_sub_abs_le_abs_sub (forward U μ σ a s) (B s)]
  intro u hu'
  obtain ⟨hr,h₁,h₂⟩ := h U hu u hu'
  have hu₂ : u ∈ Set.Icc (0:ℝ) 2 := ⟨hu'.1, hu'.2.trans (by norm_num)⟩
  rw [arrival_identity U hb ha hσ, inverseLimit]
  apply arrival_estimate hu' hr (show 0 < M+1 by linarith)
    ((hM u hu₂).trans (by linarith)) (h₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    (h₂.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    ((hU _ hr).trans_le (min_le_right _ _))
  simpa [Real.dist_eq] using hc _ hr _ hu₂
    (show dist (invClock U hb μ a u) u < η by
      rw [Real.dist_eq]
      exact h₁.trans_le (min_le_left _ _))

theorem functional_inverse {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} {U : ι → History b} {B : ℝ → ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (ha : Tendsto a l atTop)
    (hB : ContinuousOn B (Set.Icc 0 2))
    (h : TendstoUniformlyOn (fun i => forward (U i) μ σ (a i)) B l (Set.Icc 0 2)) :
    TendstoUniformlyOn (fun i => arrival (U i) hb μ σ (a i)) (inverseLimit B) l (Set.Icc 0 1) := by
  apply uniform_iff_near.mpr
  intro ε hε
  obtain ⟨δ,hδ,h'⟩ := inverse_local hb hμ hσ hB hε
  filter_upwards [ha.eventually h', uniform_iff_near.mp h δ hδ] with i hi hU
  exact hi _ hU

end
end FirstBatch.IV
