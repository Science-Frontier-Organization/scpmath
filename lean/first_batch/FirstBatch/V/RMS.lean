import FirstBatch.V.RoundMoments
import FirstBatch.V.Stopped
import FirstBatch.V.Comparison

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

abbrev Path := ℕ → Trial
def project (x : ℝ) := max 0 (min x 1)
def raw (H : ℕ) (M : ℝ) := stopped (cost H) (obs H) M
def rawJ (H : ℕ) (M : ℝ) := stopped (cost H) (proxy H) M
def estimate (D : Cap) (B : ℝ) (w : Path) :=
  if B < 4 ∨ D = some 0 then 1/2 else project (raw (horizon D B) B w)
def rms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :=
  √(∫ x, (f x - a)^2 ∂μ)

theorem project_range (x) : 0 ≤ project x ∧ project x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem project_sq {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) (x : ℝ) :
    (project x - a)^2 ≤ (x-a)^2 := by
  unfold project
  rw [max_def,min_def]
  split_ifs <;> nlinarith

theorem project_rms {f : α → ℝ} {μ : Measure α} [IsProbabilityMeasure μ]
    (mf : Measurable f) (lf : MemLp f 2 μ) {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) :
    rms μ (fun x => project (f x)) a ^ 2 ≤ variance f μ + (a - ∫ x, f x ∂μ)^2 := by
  have mp : Measurable (fun x => project (f x)) := by unfold project; fun_prop
  have i := (bounded_lp (μ:=μ) mp (fun x => project_range (f x))).sub (memLp_const a)
  have j := lf.sub (memLp_const a)
  rw [rms,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  refine (integral_mono i.integrable_sq j.integrable_sq (fun x => project_sq lo hi (f x))).trans ?_
  change ∫ x, (f x-a)^2 ∂μ ≤ _
  rw [bias_variance μ lf a,var_eq μ lf]
  exact le_of_eq (by ring)

theorem error_arith {a B A u v l y r : ℝ}
    (hb : 0 < B) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : v ≤ 8*a^2/B)
    (h : a/√B ≤ A) (hl : l ≤ y) (hy : y ≤ l + u + 2*A)
    (hr : r^2 ≤ v + (y-l)^2) : r ≤ 5*A+u := by
  have hp : 0 < √B := by positivity
  have hA : 0 ≤ A := (show 0 ≤ a/√B by positivity).trans h
  have v' : v ≤ 8*A^2 := by
    have k := pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow,Real.sq_sqrt hb.le] at k
    rw [mul_div_assoc] at hv
    linarith
  have bias := pow_le_pow_left₀ (sub_nonneg.mpr hl)
    (show y-l ≤ u+2*A by linarith) 2
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [mul_nonneg hA hu, sq_nonneg A]

variable (P : Measure Case) [IsProbabilityMeasure P] {H : ℕ} {B : ℝ}

theorem raw_stats (hh : 0 < H) (hb : 4*(H:ℝ) ≤ B) :
    (∫ w, raw H B w ∂iid (experiment P)) = lowerMean (some H) P ∧
    variance (raw H B) (iid (experiment P)) ≤ 8 * half H (marginal P)^2 / B ∧
    (∫ w, rawJ H B w ∂iid (experiment P)) = mass (some H) (marginal P) ∧
    variance (rawJ H B) (iid (experiment P)) ≤ 8 * half H (marginal P)^2 / B := by
  have p : 0 < (H:ℝ) := by positivity
  have h3 : 3*(H:ℝ) < B := by linarith
  have z := lemma51 (experiment P) (cost_bounds hh) h3 (meas_obs H) (obs_lp P H)
  have j := lemma51 (experiment P) (cost_bounds hh) h3 (meas_proxy H) (proxy_lp P H)
  exact ⟨z.1.trans (obs_mean P H),variance_upper _ (cost_bounds hh) hb (meas_obs H)
      (obs_lp P H) (obs_second P H) (mean_cost P hh).2,
    j.1.trans (proxy_mean P hh),variance_upper _ (cost_bounds hh) hb (meas_proxy H)
      (proxy_lp P H) (proxy_second P hh) (mean_cost P hh).2⟩

theorem mass_zero (F : Measure ℕ) [IsProbabilityMeasure F] : mass (some 0) F = 1 := by
  have e : latent (some 0) = fun _ => 1 := by
    funext t
    have h : ¬visible (some 0) t := by simp [visible]; omega
    exact if_neg h
  simp [mass,e]

theorem estimate_meas (D : Cap) (B : ℝ) : Measurable (estimate D B) := by
  unfold estimate
  by_cases s : B < 4 ∨ D = some 0
  · simp only [if_pos s]
    exact measurable_const
  · push_neg at s
    have m := (cost_bounds (horizon_pos s.2 s.1)).meas_stopped
      (show 0 ≤ B by linarith [s.1]) (meas_obs (horizon D B))
    simp only [if_neg (show ¬(B < 4 ∨ D = some 0) by push_neg; exact s),project,raw]
    exact measurable_const.max (m.min measurable_const)

theorem estimate_range (D : Cap) (B : ℝ) (w : Path) :
    0 ≤ estimate D B w ∧ estimate D B w ≤ 1 := by
  unfold estimate
  split_ifs
  · norm_num
  · exact project_range _

/-- (5.26), with the same estimator on all marginals and arbitrary joint laws. -/
theorem rms_upper (D : Cap) (hb : 0 < B) :
    rms (iid (experiment P)) (estimate D B) (target P) ≤
       5 * rate B (marginal P) + mass D (marginal P) := by
  have t := target_range P
  have u := (mass_range (marginal P) D).1
  have a := (rate_range (marginal P) B).1
  by_cases s : B < 4 ∨ D = some 0
  · have he : estimate D B = fun _ => 1/2 := by funext w; exact if_pos s
    rw [he,rms]
    simp [Real.sqrt_sq_eq_abs]
    have e : |1/2-target P| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    rcases s with h|rfl
    · linarith [small_budget (m:=B) (C:=2) (marginal P) (by norm_num) hb (by linarith)]
    · rw [mass_zero]; linarith
  · have he : estimate D B = fun w => project (raw (horizon D B) B w) := by
      funext w; exact if_neg s
    push_neg at s
    let H := horizon D B
    have hh : 1 ≤ H := horizon_pos s.2 s.1
    have h4 : 4*(H:ℝ) ≤ B := horizon_bounds D hb.le
    have i := interval P (some H)
    have stats := raw_stats P hh h4
    have e := project_rms ((cost_bounds hh).meas_stopped hb.le (meas_obs H))
      (stopped_lp _ (cost_bounds hh) hb.le (obs_lp P H)) t.1 t.2
    rw [he]
    unfold raw at stats
    rw [stats.1] at e
    have q := half_compare (marginal P) hb (show (H:ℝ) ≤ B by linarith)
    have bound : target P ≤ lowerMean (some H) P + mass D (marginal P) +
        2 * rate B (marginal P) := by
      have tail := tail_compare (marginal P) D hb
      change mass (some H) _ ≤ _ at tail
      linarith [i.2.2.1]
    exact error_arith hb (zero_le_one.trans (half_min _ hh)) u stats.2.1 q i.2.1 bound e

#print axioms rms_upper

end
end FirstBatch.V
