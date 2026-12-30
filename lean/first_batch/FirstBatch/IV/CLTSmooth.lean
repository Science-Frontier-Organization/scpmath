import FirstBatch.IV.CLTGaussian
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # IV §4.1. Uniform Taylor estimates with translations -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


structure Test (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  compact : HasCompactSupport f
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1

variable {f g : ℝ → ℝ} {C : ℝ}

lemma Test.mul (h : Test f) (k : Test g) : Test (fun x => f x * g x) := by
  refine ⟨h.smooth.mul k.smooth,h.compact.mul_right,fun x => ?_⟩
  exact ⟨mul_nonneg (h.range x).1 (k.range x).1,
    mul_le_one₀ (h.range x).2 (k.range x).1 (k.range x).2⟩

lemma Test.bounded (h : Test f) (x : ℝ) : |f x| ≤ 1 :=
  (abs_of_nonneg (h.range x).1).trans_le (h.range x).2

lemma Test.integrable (h : Test f) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hx : Measurable X) :
    Integrable (fun ω => f (X ω)) P := by
  exact (integrable_const (1:ℝ)).mono' (h.smooth.continuous.measurable.comp
    hx).aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.bounded _)

structure Taylor (f : ℝ → ℝ) (C : ℝ) : Prop where
  test : Test f
  nonneg : 0 ≤ C
  lip : ∀ x y, |f y - f x| ≤ C * |y-x|
  second : ∀ x, |deriv (deriv f) x / 2| ≤ C
  error : ∀ x u, |f (x+u) - (f x + deriv f x * u + deriv (deriv f) x / 2 * u^2)| ≤ C * |u|^3

lemma uniform_mvt (h : ∀ x, HasDerivAt f (g x) x) (x y : ℝ)
    (b : ∀ z, |z-x| ≤ |y-x| → |g z| ≤ C) :
    |f y - f x| ≤ C * |y-x| := by
  simp only [← Real.norm_eq_abs] at b ⊢
  exact (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h z).hasDerivWithinAt)
    (fun z hz => b z (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall,dist_eq_norm])

lemma Test.taylor (h : Test f) : ∃ C, Taylor f C := by
  obtain ⟨hf,hg⟩ := contDiff_infty_iff_deriv.mp h.smooth
  obtain ⟨hg',hj⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hj',hk⟩ := contDiff_infty_iff_deriv.mp hj
  obtain ⟨A,hA⟩ := h.compact.deriv.exists_bound_of_continuous hg.continuous
  obtain ⟨B,hB⟩ := h.compact.deriv.deriv.exists_bound_of_continuous hj.continuous
  obtain ⟨C,hC⟩ := h.compact.deriv.deriv.deriv.exists_bound_of_continuous hk.continuous
  simp only [Real.norm_eq_abs] at hA hB hC
  have ha := (abs_nonneg _).trans (hA 0)
  have hb := (abs_nonneg _).trans (hB 0)
  have hc := (abs_nonneg _).trans (hC 0)
  let K := A+B+C
  have hk0 : 0 ≤ K := by unfold K; positivity
  refine ⟨K,h,hk0,fun x y => uniform_mvt (fun z => (hf z).hasDerivAt) x y
    (fun z _ => (hA z).trans (by unfold K; linarith)),?_,?_⟩
  · intro x
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold K
    linarith [hB x]
  · intro x u
    have lip2 (y : ℝ) : |deriv (deriv f) y - deriv (deriv f) x| ≤ K * |y-x| :=
      uniform_mvt (fun z => (hj' z).hasDerivAt) x y fun z _ =>
        (hC z).trans (by unfold K; linarith)
    have err1 (y : ℝ) :
        |deriv f y - deriv f x - deriv (deriv f) x * (y-x)| ≤ K * |y-x|^2 := by
      have hm := uniform_mvt (f := fun z => deriv f z - deriv (deriv f) x*(z-x))
        (g := fun z => deriv (deriv f) z - deriv (deriv f) x)
        (fun z => by
          simpa using (hg' z).hasDerivAt.sub
            (((hasDerivAt_id' z).sub_const x).const_mul (deriv (deriv f) x))) x y
        (fun z hz => (lip2 z).trans <| mul_le_mul_of_nonneg_left hz hk0)
      simpa only [sub_self,mul_zero,sub_zero,sub_right_comm (deriv f y),sq,mul_assoc] using hm
    let r (z : ℝ) := f z - (f x + deriv f x * (z-x) + deriv (deriv f) x / 2 * (z-x)^2)
    have hr (z : ℝ) : HasDerivAt r
        (deriv f z - deriv f x - deriv (deriv f) x * (z-x)) z := by
      have hv := (hasDerivAt_id' z).sub_const x
      unfold r
      convert (hf z).hasDerivAt.sub (((hv.const_mul (deriv f x)).const_add (f x)).add
        ((hv.pow 2).const_mul (deriv (deriv f) x / 2))) using 1
      norm_num
      ring
    have hm := uniform_mvt hr x (x+u) fun z hz => (err1 z).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz 2) hk0
    have hz : r x = 0 := by simp [r]
    rw [hz,sub_zero,add_sub_cancel_left,mul_assoc,← pow_succ] at hm
    simpa only [r,add_sub_cancel_left] using hm

/-- The error remains uniform when an arbitrary real shift is added. -/
lemma Taylor.average (h : Taylor f C) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hi : Integrable X P) (hj : Integrable (fun ω => (X ω)^2) P)
    (hk : Integrable (fun ω => |X ω|^3) P)
    (hφ : Integrable (fun ω => f (x + X ω)) P)
    (h₁ : (∫ ω, X ω ∂P) = 0) :
    |(∫ ω, f (x+X ω) ∂P) - (f x + deriv (deriv f) x / 2 * (∫ ω, (X ω)^2 ∂P))| ≤
      C * (∫ ω, |X ω|^3 ∂P) := by
  let p (ω : Ω) := f x + deriv f x * X ω + deriv (deriv f) x / 2 * (X ω)^2
  have hp : Integrable p P := ((integrable_const _).add (hi.const_mul _)).add (hj.const_mul _)
  have eq : (∫ ω, p ω ∂P) = f x + deriv (deriv f) x / 2 * (∫ ω, (X ω)^2 ∂P) := by
    unfold p
    have hk0 : Integrable (fun ω => f x + deriv f x * X ω) P :=
      (integrable_const _).add (hi.const_mul _)
    rw [integral_add hk0 (hj.const_mul _),
      integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,h₁]
    simp
  rw [←eq,←integral_sub hφ hp,←integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hφ.sub hp).abs (hk.const_mul _) fun ω => h.error x (X ω))


end
end FirstBatch.IV.Grid
