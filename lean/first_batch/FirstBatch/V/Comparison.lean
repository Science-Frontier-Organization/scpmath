import FirstBatch.V.Model

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

variable {m b C : ℝ} {H t : ℕ} (F : Measure ℕ) [IsProbabilityMeasure F]

theorem weight_int (b : ℝ) : Integrable (weight b) F :=
  bounded_int (measurable_of_countable _) (weight_range b)
theorem root_int (H : ℕ) : Integrable (root H) F :=
  bounded_int (measurable_of_countable _) (billed_root H)
theorem latent_int (D : Cap) : Integrable (latent D) F :=
  bounded_int (measurable_of_countable _) (latent_range D)

theorem half_min (hp : 1 ≤ H) : 1 ≤ half H F := by
  simpa [half] using integral_mono (integrable_const (1:ℝ)) (root_int F H) (billed_one hp)

/-- The right hand side of (2.5), including non-integer cutoffs. -/
def realRoot (b : ℝ) (t : ℕ) := if t = 0 then √b else √(min (t:ℝ) b)

theorem scale_weight (hb : 0 < b) (t : ℕ) : √b * weight b t = realRoot b t := by
  unfold weight realRoot
  split_ifs with ht
  · simp
  have p : 0 < √b := by positivity
  rw [mul_min_of_nonneg _ _ p.le,mul_one,mul_div_cancel₀ _ p.ne']
  rw [min_comm]
  exact ((show Monotone Real.sqrt from fun _ _ h => Real.sqrt_le_sqrt h).map_min).symm

omit [IsProbabilityMeasure F] in
theorem eq25 (hb : 0 < b) : √b * rate b F = ∫ t, realRoot b t ∂F := by
  simp only [←scale_weight hb,integral_const_mul,rate]

theorem half_compare (hm : 0 < m) (h : (H:ℝ) ≤ m) :
    half H F / √m ≤ rate m F := by
  apply (div_le_iff₀ (by positivity : 0 < √m)).mpr
  rw [mul_comm,rate,←integral_const_mul]
  refine integral_mono (root_int F H) ((weight_int F m).const_mul _) (fun t => ?_)
  rw [scale_weight hm]
  by_cases ht : t = 0
  · rw [realRoot,if_pos ht]
    exact (billed_root H t).2.trans (Real.sqrt_le_sqrt h)
  rw [realRoot,if_neg ht,root]
  have e : billed t H ≤ t := by unfold billed hit; split_ifs <;> omega
  exact sqrt_le_sqrt (le_min (by exact_mod_cast e)
    ((Nat.cast_le.mpr (billed_le _ _)).trans h))

theorem large_weight (hc : 1 ≤ C) (hm : 0 < m) (h : m ≤ C^2*t) :
    1 ≤ C * weight m t := by
  have hc0 : 0 ≤ C := by linarith
  unfold weight
  split_ifs
  · simpa
  rw [mul_min_of_nonneg _ _ hc0,mul_one,←mul_div_assoc,le_min_iff,and_iff_right hc,
    le_div_iff₀ (by positivity : 0 < √m),one_mul]
  exact sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (by positivity)]; exact h⟩

theorem small_budget (hc : 1 ≤ C) (hm : 0 < m) (h : m ≤ C^2) :
    1 ≤ C * rate m F := by
  rw [rate,←integral_const_mul]
  have i (t : ℕ) : (1:ℝ) ≤ C * weight m t := by
    by_cases ht : t = 0
    · simpa [weight,ht]
    exact large_weight hc hm (h.trans (le_mul_of_one_le_right (sq_nonneg _)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht)))
  simpa using integral_mono (integrable_const (1:ℝ)) ((weight_int F m).const_mul C) i

theorem rate_compare (hm : 0 < m) (hb : 0 < b) (hc : 1 ≤ C) (h : b ≤ C^2*m) :
    rate m F ≤ C * rate b F := by
  have g : 0 ≤ C := by linarith
  have q : √b ≤ C*√m := Real.sqrt_le_iff.mpr ⟨by positivity,
    by rw [mul_pow,Real.sq_sqrt hm.le]; exact h⟩
  rw [rate,rate,←integral_const_mul]
  apply integral_mono (weight_int F m) ((weight_int F b).const_mul _)
  intro t
  change weight m t ≤ C*weight b t
  unfold weight
  split_ifs with ht
  · simpa
  rw [mul_min_of_nonneg _ _ g,mul_one,←mul_div_assoc]
  refine le_min ((min_le_left _ _).trans hc) ((min_le_right _ _).trans ?_)
  rw [div_le_div_iff₀ (by positivity : 0 < √m) (by positivity : 0 < √b)]
  linarith [mul_le_mul_of_nonneg_left q (sqrt_nonneg (t:ℝ))]

def horizon (D : Cap) (m : ℝ) := cutoff D ⌊m/4⌋₊

theorem horizon_bounds (D : Cap) (hm : 0 ≤ m) : 4 * (horizon D m:ℝ) ≤ m := by
  have p : (horizon D m:ℝ) ≤ m / 4 :=
    (Nat.cast_le.mpr (cutoff_le D _)).trans (Nat.floor_le (by positivity))
  linarith

theorem horizon_pos {D : Cap} (hd : D ≠ some 0) (hm : 4 ≤ m) : 1 ≤ horizon D m := by
  have hp : 1 ≤ ⌊m/4⌋₊ := Nat.le_floor (by norm_num; linarith)
  cases D with
  | none => simpa only [horizon,cutoff_none] using hp
  | some d =>
    have h : d ≠ 0 := fun e => hd (by rw [e])
    exact le_min (Nat.one_le_iff_ne_zero.mpr h) hp

theorem tail_compare (D : Cap) (hm : 0 < m) :
    mass (some (horizon D m)) F ≤ mass D F + 2 * rate m F := by
  rw [mass,mass,rate,←integral_const_mul,←integral_add (latent_int F _) ((weight_int F _).const_mul _)]
  apply integral_mono (latent_int F _) ((latent_int F _).add ((weight_int F _).const_mul _))
  intro t
  change latent (some (horizon D m)) t ≤ latent D t + 2 * weight m t
  have p := (weight_range m t).1
  by_cases h : visible D t
  · rw [show latent D t = 0 from if_pos h,zero_add]
    by_cases e : t ≤ ⌊m/4⌋₊
    · have hv : visible (some (horizon D m)) t := (cutoff_visible D _).mpr ⟨h,e⟩
      rw [latent,if_pos hv]
      positivity
    · have g := lt_of_not_ge ((Nat.le_floor_iff (by positivity : 0 ≤ m/4)).not.mp e)
      exact (latent_range _ _).2.trans (large_weight (by norm_num) hm (by linarith))
  · rw [show latent D t = 1 from if_neg h]
    linarith [(latent_range (some (horizon D m)) t).2]

end
end FirstBatch.V
