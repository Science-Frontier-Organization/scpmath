import FirstBatch.V.RMS

/-! # Exact single-round formulas in §§4.2–4.4 -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped unitInterval Classical
noncomputable section

/-- Integrating only over the independent patience variable. -/
theorem cond_obs_sq (H : ℕ) (x : Case) :
    (∫ u : I, obs H (x,u)^2) =
      if hit x.1 H then √(x.1:ℝ) * outcome x ^ 2 else 0 := by
  by_cases h : hit x.1 H
  · have ht := h.1
    have hp : 0 < √(x.1:ℝ) := by positivity
    have e (u : I) : obs H (x,u)^2 =
        if x.1 ≤ patience H u then (√(x.1:ℝ) * outcome x)^2 else 0 := by
      simp [obs,hit,ht,ite_pow]
    simp only [if_pos h,e,patience_integral ht h.2]
    field_simp
    ring
  · have e (u : I) : obs H (x,u) = 0 :=
      if_neg (fun g => h ⟨g.1,g.2.trans (patience_le H u)⟩)
    simp [h,e]

variable (P : Measure Case) [IsProbabilityMeasure P]

theorem eq411 (H : ℕ) :
    (∫ x, obs H x^2 ∂experiment P) =
      (∫ x, if hit x.1 H then √(x.1:ℝ) * outcome x ^ 2 else 0 ∂P) ∧
    (∫ x, obs H x^2 ∂experiment P) ≤ (∫ x, if hit x.1 H then √(x.1:ℝ) else 0 ∂P) ∧
    (∫ x, if hit x.1 H then √(x.1:ℝ) else 0 ∂P) ≤ half H (marginal P) := by
  have i := (obs_lp P H).integrable_sq
  have j : Integrable (fun x : Case => if hit x.1 H then √(x.1:ℝ) else 0) P := by
    refine bounded_int (C := √(H:ℝ))
      ((measurable_of_countable (fun t : ℕ => if hit t H then √(t:ℝ) else 0)).comp
        measurable_fst) ?_
    intro x
    split_ifs with h
    · exact ⟨by positivity,sqrt_le_sqrt (by exact_mod_cast h.2)⟩
    · exact ⟨le_rfl,by positivity⟩
  rw [integral_prod _ i,half,marginal_integral]
  refine ⟨by simp only [cond_obs_sq],integral_mono i.integral_prod_left j ?_,
    integral_mono j (int_root P H) ?_⟩
  · intro x
    dsimp only
    rw [cond_obs_sq]
    split_ifs
    · have h := outcome_range x
      exact mul_le_of_le_one_right (sqrt_nonneg _) (by nlinarith)
    · exact le_rfl
  · intro x
    dsimp only
    unfold root billed
    split_ifs <;> simp [sqrt_nonneg]

theorem eq412 {H : ℕ} (h : 0 < H) :
    (∫ x, proxy H x^2 ∂experiment P) = √(H:ℝ) * mass (some H) (marginal P) ∧
    √(H:ℝ) * mass (some H) (marginal P) ≤ half H (marginal P) := by
  have e (x : Trial) : proxy H x^2 = √(H:ℝ) * proxy H x := by
    unfold proxy
    split_ifs <;> ring
  have he : (∫ x, proxy H x^2 ∂experiment P) = √(H:ℝ) * mass (some H) (marginal P) := by
    simp only [e,integral_const_mul,proxy_mean P h]
  exact ⟨he,he.ge.trans (proxy_second P h)⟩

theorem eq413 (H : ℕ) (x : Trial) :
    cost H x = ∑ i ∈ range H,
      if i+1 ≤ patience H x.2 ∧ (x.1.1 = 0 ∨ i+1 ≤ x.1.1) then (1:ℝ) else 0 := by
  have e : (range H).filter (fun i => i+1 ≤ patience H x.2 ∧ (x.1.1 = 0 ∨ i+1 ≤ x.1.1)) =
      range (billed x.1.1 (patience H x.2)) := by
    ext i
    simp only [mem_filter,mem_range,billed,hit]
    have hk := patience_le H x.2
    split_ifs <;> omega
  rw [←sum_filter,e]
  simp [cost]

theorem eq414 {H : ℕ} (h : 0 < H) :
    (∫ x, cost H x ∂experiment P) = ∫ t, series (billed t H) ∂marginal P := by
  rw [integral_prod _ (cost_int P h),marginal_integral]
  simp only [cond_cost]

theorem series_sharp {m : ℕ} (h : 1 ≤ m) : series m ≤ 2 * √(m:ℝ) - 1 := by
  induction m, h using Nat.le_induction with
  | base => norm_num [series]
  | succ m _ ih =>
    have e : series (m+1) = series m + (√((m:ℝ)+1))⁻¹ := sum_range_succ _ _
    rw [e,Nat.cast_succ]
    linarith [(step_root m (Nat.cast_nonneg _)).2]

theorem done_four (w : Path) : done (cost 1) 4 w = 4 := by
  have c := cost_bounds (show 0 < 1 by decide)
  apply (c.done_eq w (by norm_num : (0:ℝ) ≤ 4) 4).mpr
  constructor
  · simpa using (c.bounds w 4).2
  · have hh := (c.bounds w 5).1
    norm_num at hh
    linarith

variable (F : Measure ℕ) [IsProbabilityMeasure F]

/-- Includes an infinite cap. The extra mass never counts a never-revealed case. -/
theorem voluntary_truncation (D : Cap) (n : ℕ) :
    mass (some (cutoff D n)) F - mass D F = F.real {t | visible D t ∧ cutoff D n < t} ∧
    mass D F ≤ mass (some (cutoff D n)) F := by
  let E := {t | visible D t ∧ cutoff D n < t}
  have e : (fun t => latent (some (cutoff D n)) t - latent D t) =
      E.indicator (fun _ => (1:ℝ)) := by
    funext t
    have ht : t ∈ E ↔ visible D t ∧ cutoff D n < t := Iff.rfl
    have hv : visible (some (cutoff D n)) t ↔ hit t (cutoff D n) := Iff.rfl
    simp only [latent,Set.indicator,ht,hv]
    have hk := cutoff_visible (t := t) D n
    unfold hit at *
    split_ifs <;> norm_num <;> omega
  have r : mass (some (cutoff D n)) F - mass D F = F.real E := by
    rw [mass,mass,←integral_sub (latent_int F _) (latent_int F _),e,
      integral_indicator_const 1 (Set.to_countable E).measurableSet,smul_eq_mul,mul_one]
  exact ⟨r,sub_nonneg.mp (r.ge.trans' measureReal_nonneg)⟩

theorem eq418 {B : ℝ} (hb : 0 < B) (hB : B ≤ 4) :
    1/2 ≤ min 1 (1 / √B) ∧ min 1 (1 / √B) ≤ rate B F := by
  refine ⟨le_min (by norm_num) ?_,?_⟩
  · have hs : √B ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    rw [le_div_iff₀ (by positivity : 0 < √B)]
    linarith
  · have h (t : ℕ) : min 1 (1 / √B) ≤ weight B t := by
      unfold weight
      split_ifs with ht
      · exact min_le_left _ _
      · refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
        simpa using sqrt_le_sqrt (show (1:ℝ) ≤ t from by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht)
    simpa [rate] using integral_mono (integrable_const _) (weight_int F B) h

end
end FirstBatch.V
