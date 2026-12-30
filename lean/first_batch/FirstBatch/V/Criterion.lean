import FirstBatch.V.Adaptive
import Mathlib.Analysis.Asymptotics.Defs

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Asymptotics Topology
open scoped ENNReal

theorem bounded_mct (μ : Measure α) {g : α → ℝ} (mg : Measurable g)
    (gg : ∀ x, 0 ≤ g x) {f : ℕ → α → ℝ} {C : ℝ} (mf : ∀ n, Measurable (f n))
    (pf : ∀ n x, 0 ≤ f n x) (i : ∀ n, Integrable (f n) μ)
    (mono : Monotone f) (dom : ∀ x, ∃ n, g x ≤ f n x)
    (bound : ∀ n, (∫ x, f n x ∂μ) ≤ C) : Integrable g μ := by
  let z (n : ℕ) (x) := ENNReal.ofReal (f n x)
  have h : Monotone z := fun n k h x => ENNReal.ofReal_le_ofReal (mono h x)
  have q (x) : ENNReal.ofReal (g x) ≤ ⨆ n, z n x := by
    obtain ⟨n,hn⟩ := dom x
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal hn)
  refine ⟨mg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall gg)).mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono q)
  rw [lintegral_iSup (fun n => (mf n).ennreal_ofReal) h]
  refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r:=C))
  intro n
  rw [←ofReal_integral_eq_lintegral_ofReal (i n) (Eventually.of_forall (pf n))]
  exact ENNReal.ofReal_le_ofReal (bound n)

def finiteTimes (F : Measure ℕ) := ∀ᵐ t ∂F, t ≠ 0
def rootTime (t : ℕ) := √(t:ℝ)

variable {F : Measure ℕ} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem finite_mass (h : finiteTimes F) : mass none F = 0 := by
  unfold mass
  apply integral_eq_zero_of_ae
  filter_upwards [h] with t ht
  exact if_pos (show visible none t from ⟨Nat.pos_of_ne_zero ht,le_rfl⟩)

theorem root_monotone : Monotone root := by
  intro j k hj t
  apply sqrt_le_sqrt
  apply Nat.cast_le.mpr
  have e := billed_combine t hj
  exact e.ge.trans (min_le_left _ _)

theorem root_real (n : ℕ) : root n = realRoot (n:ℝ) := by
  funext t
  unfold root realRoot billed
  by_cases ht : t=0
  · simp [ht,hit]
  by_cases h : t ≤ n
  · have g : hit t n := ⟨Nat.pos_of_ne_zero ht,h⟩
    rw [if_pos g,if_neg ht,min_eq_left (Nat.cast_le.mpr h)]
  · have g : ¬hit t n := fun p => h p.2
    rw [if_neg g,if_neg ht,min_eq_right (Nat.cast_le.mpr (le_of_not_ge h))]

theorem half_rate (F : Measure ℕ) (n : ℕ) (h : 0 < n) :
    half n F = √(n:ℝ) * rate n F := by
  rw [half,root_real,eq25 F (by positivity)]

theorem half_mono (F : Measure ℕ) [IsProbabilityMeasure F] : Monotone (fun n => half n F) :=
  fun _ _ h => integral_mono (root_int _ _) (root_int _ _) (root_monotone h)

theorem finite_of_half_bound {C : ℝ} (e : ∀ᶠ n in atTop, half n F ≤ C) :
    Integrable rootTime F := by
  obtain ⟨M,h⟩ := eventually_atTop.mp e
  refine bounded_mct F (measurable_of_countable _) (fun _ => sqrt_nonneg _)
    (f:=root) (C:=C) (fun _ => measurable_of_countable _) (fun _ _ => sqrt_nonneg _)
    (root_int F) root_monotone ?_ ?_
  · intro t
    refine ⟨t,?_⟩
    simp [rootTime,root,billed]
  · intro n
    exact (half_mono F (le_max_left n M)).trans (h _ (le_max_right _ _))

theorem half_diverges (g : ¬Integrable rootTime F) :
    Tendsto (fun n => half n F) atTop atTop := by
  apply (half_mono F).tendsto_atTop_atTop
  intro b
  by_contra! h
  exact g (finite_of_half_bound (C:=b) (Eventually.of_forall fun n => (h n).le))

theorem half_upper (h : finiteTimes F) (g : Integrable rootTime F) (n : ℕ) :
    half n F ≤ ∫ t, rootTime t ∂F := by
  apply integral_mono_ae (root_int F n) g
  filter_upwards [h] with t ht
  apply sqrt_le_sqrt
  apply Nat.cast_le.mpr
  unfold billed hit
  split_ifs <;> omega

def noCapRisk (F : Measure ℕ) (n : ℕ) := rootRisk F (adaptive none n)

/-- (2.7). The risk is for the same unit-by-unit adaptive class, not
an auxiliary nonadaptive benchmark. -/
theorem eq27 (h : finiteTimes F) :
    noCapRisk F =O[atTop] (fun n : ℕ => 1/√(n:ℝ)) ↔ Integrable rootTime F := by
  have a (n : ℕ) (hn : 0 < n) :
      rate n F / 130 ≤ noCapRisk F n ∧ noCapRisk F n ≤ 5 * rate n F := by
    have g := root_bounds (adaptive_class F none (Nat.cast_nonneg n)) (by positivity)
    simpa only [benchmark,finite_mass h,add_zero,noCapRisk] using g
  constructor
  · intro g
    obtain ⟨C,hC⟩ := isBigO_iff.mp g
    apply finite_of_half_bound (C:=130*C)
    filter_upwards [hC,eventually_gt_atTop (0:ℕ)] with n hn pn
    have q := (a n pn).1
    have z : 0 < √(n:ℝ) := by positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/√(n:ℝ)),
      ←mul_div_assoc,mul_one] at hn
    rw [half_rate _ n pn,mul_comm]
    have b := ((le_abs_self _).trans hn)
    linarith [mul_le_mul_of_nonneg_right q z.le,(le_div_iff₀ z).mp b]
  · intro g
    apply IsBigO.of_bound (5 * ∫ t, rootTime t ∂F)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n pn
    have p := a n pn
    have z : 0 < √(n:ℝ) := by positivity
    have b : 0 ≤ noCapRisk F n := by linarith [(rate_range F n).1]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg b,
      abs_of_pos (by positivity : 0 < 1/√(n:ℝ)),←mul_div_assoc,mul_one,le_div_iff₀ z]
    have q := half_upper h g n
    rw [half_rate _ _ pn] at q
    linarith [mul_le_mul_of_nonneg_right p.2 z.le]

#print axioms eq27

end
end FirstBatch.V
