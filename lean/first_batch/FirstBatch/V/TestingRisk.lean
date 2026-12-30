import FirstBatch.V.Testing
import FirstBatch.V.RMS
import FirstBatch.V.MGF

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
/-- Statements of risk use an explicit integrability requirement. This avoids
the convention that a divergent Bochner integral has value zero. -/
def Accurate (μ : Measure α) (y r δ : ℝ) (f : α → ℝ) :=
  1-δ ≤ μ.real {x | |f x-y| ≤ r}
def Quadratic (μ : Measure α) (y r : ℝ) (f : α → ℝ) :=
  Integrable (fun x => (f x-y)^2) μ ∧ (∫ x, (f x-y)^2 ∂μ) ≤ r^2

theorem meas_within {f : α → ℝ} (mf : Measurable f) (y r : ℝ) :
    MeasurableSet {x | |f x-y| ≤ r} :=
  measurableSet_le (continuous_abs.measurable.comp (mf.sub_const y)) measurable_const

theorem of_rms (μ : Measure α) [IsProbabilityMeasure μ] {r y : ℝ} {f : α → ℝ}
    (mf : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (h : rms μ f y ≤ r) :
    Quadratic μ y r f := by
  have i := ((bounded_lp (μ:=μ) mf hf).sub (memLp_const y)).integrable_sq
  exact ⟨i,(Real.sqrt_le_iff.mp h).2⟩

theorem by_markov (μ : Measure α) [IsProbabilityMeasure μ] {y r z : ℝ} {f : α → ℝ}
    (mf : Measurable f) (p : 0 < z) (q : 10*r^2 ≤ z^2) (h : Quadratic μ y r f) :
    Accurate μ y z (1/10) f := by
  let A := {x | |f x-y| ≤ z}
  have e (x) (hx : x ∈ Aᶜ) : z^2 ≤ (f x-y)^2 := by
    rw [←sq_abs (f x-y)]
    exact pow_le_pow_left₀ p.le (le_of_not_ge hx) _
  have m := (markov_on μ (A:=Aᶜ) (sq_nonneg z) (fun _ => sq_nonneg _) h.1 e).trans h.2
  have b : μ.real Aᶜ ≤ 1/10 := le_of_mul_le_mul_left (by linarith) (pow_pos p 2)
  rw [measureReal_compl (meas_within mf _ _)] at b
  have k : μ.real Set.univ = 1 := by simp
  rw [k] at b
  change 1-1/10 ≤ μ.real A
  linarith

theorem within_push {β : Type*} [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {g : α → β} (pg : MeasurePreserving g μ ν) {f : β → ℝ} {y r δ : ℝ}
    (mf : Measurable f) (h : Accurate ν y r δ f) :
    Accurate μ y r δ (fun x => f (g x)) := by
  exact h.trans_eq (push_prob pg (meas_within mf y r)).symm

theorem quadratic_push {β : Type*} [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {g : α → β} (pg : MeasurePreserving g μ ν) {f : β → ℝ} {y r : ℝ}
    (mf : Measurable f) (h : Quadratic ν y r f) :
    Quadratic μ y r (fun x => f (g x)) :=
  ⟨(pg.integrable_comp h.1.aestronglyMeasurable).mpr h.1,
    (pull pg (show Measurable fun x => (f x-y)^2 by fun_prop)).le.trans h.2⟩

namespace Selection
variable {μ : Measure α} [IsProbabilityMeasure μ] {d : Tilt μ} (s : Selection d)

/-- Information obstruction used for both general costs and retries. -/
theorem gap {δ R y z r : ℝ} {f : (ℕ → α) → ℝ}
    (stop : s.Stops) (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R)
    (hd : 0 < δ) (hs : δ ≤ 1/10) (hR : R ≤ confidenceLog δ / 64)
    (mf : Measurable f) (rf : s.Reads f)
    (hp : Accurate (iid μ) (y+z) r δ f)
    (hn : Accurate (iid μ) (y-z) r δ (fun w => f (d.all w))) :
    z ≤ r := by
  by_contra! no
  let A := {w | y < f w}
  have ma : MeasurableSet A := measurableSet_lt measurable_const mf
  have a : 1-δ ≤ (iid μ).real A := by
    refine hp.trans (measureReal_mono ?_)
    intro w hw
    have := (abs_le.mp (show |f w-(y+z)| ≤ r from hw)).1
    change y < f w
    linarith
  have b : (iid μ).real (d.all ⁻¹' A) ≤ δ := by
    have t : 1-δ ≤ (iid μ).real (d.all ⁻¹' A)ᶜ := by
      refine hn.trans (measureReal_mono ?_)
      intro w hw
      have := (abs_le.mp (show |f (d.all w)-(y-z)| ≤ r from hw)).2
      change ¬y < f (d.all w)
      linarith
    rw [measureReal_compl (d.meas_all ma)] at t
    have h : (iid μ).real Set.univ = 1 := by simp
    linarith
  have q := s.testing stop hK ma hd hs (fun w v h e => by
    simp only [A,Set.mem_setOf_eq,rf w v h e]) a b
  linarith [(binary_kl hd hs).2,s.chain stop hK,log_min hd hs]

theorem gap_rms {R y z r : ℝ} {f : (ℕ → α) → ℝ}
    (stop : s.Stops) (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R)
    (hR : R ≤ confidenceLog (1/10) / 64) (hr : 0 ≤ r) (mf : Measurable f) (rf : s.Reads f)
    (hp : Quadratic (iid μ) (y+z) r f)
    (hn : Quadratic (iid μ) (y-z) r (fun w => f (d.all w))) :
    z ≤ √10*r := by
  by_contra! no
  let a := (√10*r+z)/2
  have b : 0 ≤ √10*r := by positivity
  have g : √10*r < a := by unfold a; linarith
  have q : 10*r^2 ≤ a^2 := by
    have v := pow_le_pow_left₀ b g.le 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)] at v
  have u := s.gap stop hK (by norm_num) le_rfl hR mf rf
    (by_markov _ mf (b.trans_lt g) q hp)
    (by_markov _ (mf.comp d.meas_all) (b.trans_lt g) q hn)
  unfold a at u
  linarith

end Selection

#print axioms Selection.gap_rms

end
end FirstBatch.V
