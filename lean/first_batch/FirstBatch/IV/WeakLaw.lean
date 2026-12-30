import FirstBatch.IV.PathLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Portmanteau convergence and moments of unbounded observables

At each fixed time, a path transfer gives weak convergence in mathlib's
space of probability measures. A second moment bound on an observable
extends this convergence to its expectation. The integrability of the
limiting observable is a conclusion of the proof.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction Classical

namespace FirstBatch.IV
noncomputable section

variable {ι α : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]

def probabilityLaw {D : Type*} [MeasurableSpace D] (ν : Measure D)
    (h : IsProbabilityMeasure ν) : ProbabilityMeasure D := ⟨ν,h⟩

theorem weak_of_open {P : ι → Measure α} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure α} [IsProbabilityMeasure Q]
    (h : ∀ E, IsOpen E → Q E ≤ liminf (fun i => P i E) l) :
    Tendsto (fun i => probabilityLaw (P i) inferInstance) l
      (𝓝 (probabilityLaw Q inferInstance)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
    (μ := Q) (μs := fun n => P (a n)) fun f hf =>
      integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure hf
        (fun E he => (h E he).trans (liminf_le_liminf_of_le ha))

variable {Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    {S : Set ℝ} {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → Trajectory}
    {Q : Measure Ω'} {Y : Ω' → Trajectory}

omit [l.IsCountablyGenerated] in
lemma PathLimit.eval_open (h : PathLimit S l P X Q Y) {t : ℝ} (ht : t ∈ S)
    {G : Set ℝ} (hg : IsOpen G) :
    Q {ω | Y ω t ∈ G} ≤ liminf (fun i => P i {ω | X i ω t ∈ G}) l := by
  apply h {f | f t ∈ G}
  intro f hf
  obtain ⟨δ,hd,hs⟩ := Metric.isOpen_iff.mp hg _ hf
  refine ⟨δ,hd,fun g hgf => hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hgf t ht

/-- Actual weak convergence in mathlib's topology at any fixed time. -/
lemma PathLimit.eval [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (h : PathLimit S l P X Q Y) {t : ℝ} (ht : t ∈ S)
    (hx : ∀ i, Measurable fun ω => X i ω t) (hy : Measurable fun ω => Y ω t) :
    Tendsto (fun i => probabilityLaw ((P i).map (fun ω => X i ω t))
        (isProbabilityMeasure_map (hx i).aemeasurable)) l
      (𝓝 (probabilityLaw (Q.map (fun ω => Y ω t)) (isProbabilityMeasure_map hy.aemeasurable))) := by
  haveI : ∀ i, IsProbabilityMeasure ((P i).map (fun ω => X i ω t)) :=
    fun i => isProbabilityMeasure_map (hx i).aemeasurable
  haveI : IsProbabilityMeasure (Q.map (fun ω => Y ω t)) :=
    isProbabilityMeasure_map hy.aemeasurable
  apply weak_of_open (P := fun i => (P i).map (fun ω => X i ω t))
    (Q := Q.map (fun ω => Y ω t))
  intro E he
  rw [Measure.map_apply hy he.measurableSet]
  simp_rw [fun i => Measure.map_apply (hx i) he.measurableSet (μ := P i)]
  exact h.eval_open ht he

section Moments

variable {f : ℝ → ℝ} {C K : ℝ}

def clip (K x : ℝ) := max (-K) (min K x)

lemma clip_bound (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_error (hK : 0 < K) (x : ℝ) : |x - clip K x| ≤ x^2 / K := by
  unfold clip
  rw [le_div_iff₀ hK]
  rcases le_total x (-K) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h), abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (x+K)]
  · rcases le_total x K with hx|hx
    · rw [min_eq_right hx, max_eq_right h, sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
    · rw [min_eq_left hx, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (x-K)]

def clipped (hf : Continuous f) (hK : 0 ≤ K) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clip K (f x))
    (continuous_const.max (continuous_const.min hf)) K
    (fun x => by rw [Real.norm_eq_abs]; exact clip_bound hK _)

lemma clip_integral_error {ν : Measure ℝ} [IsProbabilityMeasure ν] (hf : Continuous f)
    (hK : 0 < K) (hi : Integrable (fun x => f x ^ 2) ν)
    (hb : (∫ x, f x ^ 2 ∂ν) ≤ C) :
    |(∫ x, f x ∂ν) - ∫ x, clipped hf hK.le x ∂ν| ≤ C/K := by
  have hf' : Integrable f ν := by
    apply ((integrable_const (μ := ν) (1:ℝ)).add hi).mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖f x‖ ≤ 1 + (f x)^2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (f x - 1), sq_nonneg (f x + 1)]
  have hk := (clipped hf hK.le).integrable (μ := ν)
  rw [← integral_sub hf' hk]
  apply (abs_integral_le_integral_abs).trans
  calc
    _ ≤ ∫ x, f x^2 / K ∂ν :=
      integral_mono (hf'.sub hk).abs (hi.div_const _) fun x => clip_error hK _
    _ = (∫ x, f x ^ 2 ∂ν) / K := integral_div _ _
    _ ≤ C / K := div_le_div_of_nonneg_right hb hK.le

lemma limit_second_moment {ν : ℕ → Measure ℝ} {ρ : Measure ℝ}
    (hf : Continuous f)
    (h : ∀ E, IsOpen E → ρ E ≤ liminf (fun n => ν n E) atTop)
    (hb : ∀ᶠ n in atTop, Integrable (fun x => f x ^ 2) (ν n) ∧
      (∫ x, f x ^ 2 ∂ν n) ≤ C) :
    Integrable (fun x => f x ^ 2) ρ ∧ (∫ x, f x ^ 2 ∂ρ) ≤ C := by
  have h₁ := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (hf.pow 2) (fun x => sq_nonneg (f x)) h
  have h₂ : (∫⁻ x, ENNReal.ofReal (f x^2) ∂ρ) ≤ ENNReal.ofReal C := by
    apply h₁.trans
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hb] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_of_all _ (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hi : Integrable (fun x => f x ^ 2) ρ :=
    ⟨(hf.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all ρ (fun x => sq_nonneg (f x)))).mpr
        (h₂.trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨n,hn⟩ := hb.exists
  have hC := (integral_nonneg (fun _ => sq_nonneg _)).trans hn.2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))] at h₂
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp h₂⟩

/-- Convergence of a continuous unbounded test from its bounded second moment. -/
theorem continuous_moment_limit {ν : ι → Measure ℝ} {ρ : Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure ρ]
    (hf : Continuous f)
    (h : ∀ E, IsOpen E → ρ E ≤ liminf (fun i => ν i E) l)
    (hb : ∀ᶠ i in l, Integrable (fun x => f x ^ 2) (ν i) ∧
      (∫ x, f x ^ 2 ∂ν i) ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂ρ)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  have hm := ha.eventually hb
  have h₀ := limit_second_moment (ν := fun n => ν (a n)) (ρ := ρ) hf
    (fun E he => (h E he).trans (liminf_le_liminf_of_le ha)) hm
  have hC := (integral_nonneg (fun _ => sq_nonneg _)).trans h₀.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 3*C/ε + 1
  have hK : 0 < K := by unfold K; positivity
  have hd : C/K < ε/3 := by
    rw [div_lt_iff₀ hK]
    unfold K
    rw [mul_add, show ε / 3 * (3 * C / ε) = C by field_simp; ring]
    linarith
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (weak_of_open h) (clipped hf hK.le)).comp ha
  filter_upwards [hm, Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with n hn hn'
  simp only [Function.comp_apply, Real.dist_eq] at hn' ⊢
  change |(∫ x, clipped hf hK.le x ∂ν (a n)) - ∫ x, clipped hf hK.le x ∂ρ| < ε/3 at hn'
  have hu := (clip_integral_error hf hK hn.1 hn.2).trans_lt hd
  have hv := (clip_integral_error hf hK h₀.1 h₀.2).trans_lt hd
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ (∫ x, clipped hf hK.le x ∂ν (a n)) _).trans_lt
    (by linarith [(abs_sub_le (∫ x, clipped hf hK.le x ∂ν (a n))
      (∫ x, clipped hf hK.le x ∂ρ) (∫ x, f x ∂ρ))])

end Moments
end
end FirstBatch.IV
