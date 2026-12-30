import FirstBatch.V.Minimax
import FirstBatch.V.AppendixA

/-! # The exact Markov conversion and the endpoint of the Chernoff bound -/

namespace FirstBatch.V
open MeasureTheory Filter Topology Real
noncomputable section

variable {α : Type*} [MeasurableSpace α]

theorem markov_ten (μ : Measure α) [IsProbabilityMeasure μ] {y r : ℝ} {f : α → ℝ}
    (mf : Measurable f) (hr : 0 ≤ r) (h : Quadratic μ y r f) :
    Accurate μ y (√10 * r) (1/10) f := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    have e : ∫ x, (f x-y)^2 ∂μ = 0 :=
      le_antisymm (by simpa using h.2) (integral_nonneg fun _ => sq_nonneg _)
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) h.1).mp e
    have ha : {x | |f x-y| ≤ √10 * 0} =ᵐ[μ] Set.univ := by
      filter_upwards [he] with x hx
      have ht : (f x-y)^2 = 0 := hx
      have hs : f x-y = 0 := sq_eq_zero_iff.mp ht
      change (|f x-y| ≤ √10 * 0) = (x ∈ Set.univ)
      simp [hs]
    rw [Accurate,measureReal_congr ha]
    norm_num
  · exact by_markov μ mf (by positivity) (by rw [mul_pow,sq_sqrt (by norm_num)]) h

theorem eq313 (μ : Measure α) [IsProbabilityMeasure μ] {y r : ℝ} {f : α → ℝ}
    (mf : Measurable f) (hr : 0 ≤ r) (h : Quadratic μ y r f) :
    μ.real {x | √10 * r < |f x-y|} ≤ 1/10 := by
  have d := markov_ten μ mf hr h
  unfold Accurate at d
  rw [show {x | √10 * r < |f x-y|} = {x | |f x-y| ≤ √10 * r}ᶜ by ext x; simp,
      measureReal_compl (meas_within mf _ _)]
  rw [show μ.real Set.univ = 1 by simp]
  linarith

variable {F : Measure ℕ} [IsProbabilityMeasure F] {D : Cap} {B δ : ℝ} {A : Set (Path → ℝ)}

theorem hpRisk_markov (cls : Between F D B A) (hb : 0 < B) :
    hpRisk F A (1/10) ≤ √10 * rootRisk F A := by
  have h0 := (rate_range F B).1
  have h1 := (mass_range F D).1
  rw [mul_comm,←div_le_iff₀ (by positivity : (0:ℝ) < √10)]
  refine (best_bounds (l := hpRisk F A (1/10) / √10)
    (cls.upper _ (rmsPlan D hb)) (by positivity) (rms_uniform F D hb) ?_).1
  intro f hf r hr u
  obtain ⟨p,_⟩ := cls.lower f hf
  have hw : UniformHP F f (√10*r) (1/10) := fun P _ h =>
    markov_ten _ p.measurable hr (u P h)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < √10),mul_comm r]
  exact (best_bounds (C := fun g z => UniformHP F g z (1/10)) hf (by positivity)
    hw (fun _ _ _ a _ => a)).2

theorem eq39 (cls : Between F D B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    rate (B/confidenceLog δ) F / 32 ≤ hpRisk F A δ := by
  have h0 := (rate_range F (B/confidenceLog δ)).1
  have h1 := (mass_range F D).1
  refine (best_bounds (l := rate (B/confidenceLog δ) F / 32)
    (C := fun f r => UniformHP F f r δ) (cls.upper _ (hpPlan D hb hd hs))
    (by unfold bound; positivity) (hp_uniform F D hb hd hs) ?_).1
  intro f hf r _ u
  obtain ⟨p,w⟩ := cls.lower f hf
  exact p.proposition31 hb hd hs w u

theorem eq312 (cls : Between F D B A) (hb : 0 < B) :
    rate B F / (32 * √10) ≤ rootRisk F A := by
  have h0 := (rate_range F B).1
  have h1 := (mass_range F D).1
  refine (best_bounds (l := rate B F / (32 * √10))
    (cls.upper _ (rmsPlan D hb)) (by positivity) (rms_uniform F D hb) ?_).1
  intro f hf r hr u
  obtain ⟨p,w⟩ := cls.lower f hf
  rw [←div_div,div_le_iff₀ (by positivity : (0:ℝ) < √10),mul_comm r]
  exact p.corollary31 hb hr w u

/-- At success probability one, the displayed positive-parameter
formula has infimum zero. For positive sample size no finite parameter
attains it. -/
theorem chernoff_one {n : ℕ} (hn : 0 < n) :
    (∀ θ : ℝ, 0 < chernoffRhs 1 θ n) ∧
    Tendsto (fun θ : ℝ => chernoffRhs 1 θ n) atTop (𝓝 0) := by
  have e (θ : ℝ) : chernoffRhs 1 θ n = exp (-(θ*((n:ℝ)/2))) := by
    rw [chernoffRhs,sub_self,zero_add,one_mul,←exp_nat_mul,←exp_add]
    congr 1
    ring
  simp only [e]
  exact ⟨fun _ => exp_pos _,tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (by positivity : (0:ℝ) < (n:ℝ)/2))⟩

theorem leftTail_one (μ : Measure α) [IsProbabilityMeasure μ] {E : Set α}
    (hE : MeasurableSet E) (h : μ.real E = 1) {n : ℕ} (hn : 0 < n) :
    leftTail μ E n = 0 := by
  refine le_antisymm (ge_of_tendsto (chernoff_one hn).2 ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
  simpa only [h] using eqA4 μ hE n hθ

end
end FirstBatch.V
