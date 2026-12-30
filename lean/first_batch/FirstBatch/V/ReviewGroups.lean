import FirstBatch.V.AppendixA
import FirstBatch.V.GroupPlan

/-! # Exact constants and simultaneous identification-interval coverage -/

namespace FirstBatch.V
open MeasureTheory Real Finset
open scoped Classical
noncomputable section

variable {α : Type*} [MeasurableSpace α]
variable {X : α → ℝ} {a m B δ : ℝ}

theorem eq611 (μ : Measure α) [IsProbabilityMeasure μ] (c : Cost X m) (hm : 0 < m)
    (ha : a ≤ ∫ x, X x ∂μ) (k : ℕ) :
    (∫ w, exp (-(1/m)*spent X k w) ∂iid μ) ≤ (1-slope*a/m)^k ∧
    (1-slope*a/m)^k ≤ exp (k * (-slope*a/m)) := by
  have e (x) : -(1/m)*X x = -(X x/m) := by ring
  have i : Integrable (fun x => exp (-(1/m)*X x)) μ := by
    apply bounded_int (C := 1) (measurable_const.mul c.meas).exp
    intro x
    rw [e]
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (c.nonneg x) hm.le))⟩
  have j := ((c.int μ).div_const m).const_mul slope
  have p : (∫ x, exp (-(1/m)*X x) ∂μ) ≤ ∫ x, 1 - slope*(X x/m) ∂μ := by
    refine integral_mono i ((integrable_const _).sub j) (fun x => ?_)
    rw [e]
    exact exp_secant (div_nonneg (c.nonneg x) hm.le) ((div_le_one hm).mpr (c.hi _))
  erw [integral_sub (integrable_const _) j,integral_const_mul,integral_div] at p
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at p
  have z : 0 ≤ ∫ x, exp (-(1/m)*X x) ∂μ := integral_nonneg fun _ => (exp_pos _).le
  have t : (∫ x, exp (-(1/m)*X x) ∂μ) ≤ 1 - slope*a/m := by
    rw [mul_div_assoc]
    exact p.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ha hm.le) (by linarith [slope_half])) _)
  rw [exp_sum μ c.meas,exp_nat_mul]
  exact ⟨pow_le_pow_left₀ z t _,pow_le_pow_left₀ (z.trans t)
    (by convert Real.add_one_le_exp (-slope*a/m) using 1; ring) _⟩

theorem eq616 : 1/32 + 2 * (8/16^2) + exp (1-64*(1-exp (-1))) < 1/10 := by
  have h := tiny_tail
  unfold slope at h
  linarith

theorem eq627 (hd : 0 < δ) (hs : δ ≤ 1/10) :
    exp (-(groups δ:ℝ) * halfKL (9/10)) ≤ exp (-(4.08:ℝ)*confidenceLog δ) ∧
    exp (-(4.08:ℝ)*confidenceLog δ) ≤ δ := by
  constructor
  · rw [exp_le_exp]
    have t := mul_le_mul_of_nonneg_left halfKL_nine.2.le (groups_pos δ).le
    linarith [groups_lower δ]
  · have h := log_min hd hs
    rw [confidenceLog,one_div,log_inv] at h ⊢
    exact (Real.le_log_iff_exp_le hd).mp (by linarith)

theorem eq631 (hd : 0 < δ) (hs : δ ≤ 1/10) (h : 4 * (groups δ:ℝ) ≤ B) :
    B / (2 * groups δ) ≤ allowance B δ ∧
    B / (allowance B δ * confidenceLog δ) ≤ 2 * groups δ / confidenceLog δ ∧
    2 * groups δ / confidenceLog δ ≤ 2 * (8+2/confidenceLog δ) ∧
    2 * (8+2/confidenceLog δ) ≤ 18 := by
  have p := log_min hd hs
  have l : 0 < confidenceLog δ := by linarith
  have g := groups_pos δ
  have m := (group_large p h).1
  have r : B / (2 * groups δ) ≤ allowance B δ := by
    have t : B/groups δ < allowance B δ + 1 := Nat.lt_floor_add_one _
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * groups δ)]
    linarith [(div_le_iff₀ g).mp (show B/groups δ ≤ 2*allowance B δ by linarith)]
  refine ⟨r,?_,?_,?_⟩
  · rw [←div_div]
    refine div_le_div_of_nonneg_right ?_ l.le
    rw [div_le_iff₀ (by linarith : 0 < allowance B δ)]
    linarith [(div_le_iff₀ (by positivity : (0:ℝ) < 2 * groups δ)).mp r]
  · rw [div_le_iff₀ l, mul_assoc,add_mul,div_mul_cancel₀ _ l.ne']
    linarith [(groups_upper p).1]
  · linarith [(div_le_one l).mpr p]

theorem rate_ratio (F : Measure ℕ) [IsProbabilityMeasure F] {b₁ b₂ : ℝ}
    (h₁ : 0 < b₁) (h₂ : b₁ ≤ b₂) :
    rate b₁ F ≤ √(b₂ / b₁) * rate b₂ F := by
  have hp := h₁.trans_le h₂
  apply rate_compare F h₁ hp
  · simpa using sqrt_le_sqrt ((one_le_div h₁).mpr h₂)
  · rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ h₁.ne']

def includes (l u L : ℝ) (b : Band) :=
  b.1 ≤ l ∧ l + u ≤ b.2 ∧ length b ≤ L

/-- The same majority certifies both extremes of the identification interval. -/
theorem eq625 (P : Measure Case) [IsProbabilityMeasure P] (D : Cap)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    let H := horizon D (allowance B δ)
    let l := lowerMean (some H) P
    let u := mass (some H) (marginal P)
    1-δ ≤ (grouped P).real {v | includes l u (bound D B δ (marginal P)) (finalBand D B δ v)} := by
  intro H l u
  let m := allowance B δ
  let F := marginal P
  let a := half H F
  have p := log_min hd hs
  have r := interval P (some H)
  by_cases s : B < 4 * groups δ ∨ D = some 0
  · have e (v : Groups) : includes l u (bound D B δ F) (finalBand D B δ v) := by
      rw [finalBand,if_pos s]
      exact ⟨r.1,r.2.2.2,by simpa [length,full] using full_bound F hb p s⟩
    have ee : {v | includes l u (bound D B δ F) (finalBand D B δ v)} = Set.univ :=
      Set.eq_univ_of_forall e
    rw [ee]
    simp
    linarith
  simp only [finalBand,if_neg s]
  push_neg at s
  have g : 4 ≤ m := (group_large p s.1).1
  have hm : 0 < m := by linarith
  have h : 1 ≤ H := horizon_pos s.2 g
  have ha : 0 < a := zero_lt_one.trans_le (half_min F h)
  refine amplify (iid (experiment P)) hd (k := groupIndex δ) (groups_lower δ)
    (meas_good h hm a l u) (lemma62 P h (horizon_bounds D hm.le)) ?_
  intro v G sub big ok
  have goodB (i : ℕ) (hi : i ∈ G) :=
    (group_tight (w := v i) hm ha r.1 (mass_range F (some H)).1 r.2.2.2 (ok i hi)).1
  have both (y : ℝ) (hy : l ≤ y) (hu : y ≤ l+u) :=
    combine_tight (b := fun i => groupBand H m (v i)) sub big r.1 r.2.2.2
      (show 0 ≤ 4 * (66560*a/√m) by positivity) hy hu goodB
  have lu := le_add_of_nonneg_right (a := l) (mass_range F (some H)).1
  have lo := both l le_rfl lu
  have hi := both (l+u) lu le_rfl
  exact ⟨lo.1.1,hi.1.2,lo.2.trans (length_bound F D hb p s.1)⟩

theorem eq625_path (P : Measure Case) [IsProbabilityMeasure P] (D : Cap)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    let H := horizon D (allowance B δ)
    let l := lowerMean (some H) P
    let u := mass (some H) (marginal P)
    1-δ ≤ (dataLaw P).real {w | includes l u (bound D B δ (marginal P)) (reportedBand D B δ w)} := by
  intro H l u
  have g := final_meas D B hd hs
  have e : MeasurableSet {v | includes l u (bound D B δ (marginal P)) (finalBand D B δ v)} :=
    (measurableSet_le g.fst measurable_const).inter
      ((measurableSet_le measurable_const g.snd).inter
        (measurableSet_le (g.snd.sub g.fst) measurable_const))
  exact (eq625 P D hb hd hs).trans_eq (push_prob (grid_law (experiment P)) e).symm

end
end FirstBatch.V
