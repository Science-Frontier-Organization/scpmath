import FirstBatch.IV.Adder
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-! # Passage scales and the algebra of functional inversion -/

open Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

/-- Uniformity up to zero for a linearly rescaled monotone function.
This avoids having to intersect uncountably many almost sure events. -/
lemma uniform_dilation {f : ℝ → ℝ} {c : ℝ} (hf : Monotone f)
    (hn : ∀ t, 0 ≤ f t) (hc : 0 ≤ c)
    (hl : Tendsto (fun x => f x / x) atTop (𝓝 c)) :
    TendstoUniformlyOn (fun x u => f (x*u) / x) (fun u => c*u) atTop (Set.Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hl ε hε).and (eventually_gt_atTop 0))
  have hM₀ := (hM M le_rfl).2
  filter_upwards [eventually_gt_atTop 0,
    eventually_gt_atTop ((f M + c * M) / ε)] with x hx hx' u hu
  rw [Real.dist_eq, abs_sub_comm]
  by_cases h : M ≤ x*u
  · have ha : 0 < x*u := hM₀.trans_le h
    have hpu := pos_of_mul_pos_right ha hx.le
    have hd := (hM (x*u) h).1
    rw [Real.dist_eq] at hd
    rw [show f (x*u)/x - c*u = (f (x*u)/(x*u) - c)*u by field_simp; ring,
      abs_mul, abs_of_pos hpu]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt hd
  · have h₁ := hf (not_le.mp h).le
    have h₂ := mul_le_mul_of_nonneg_left (not_le.mp h).le hc
    have h₃ := (div_lt_iff₀ hε).mp hx'
    rw [div_sub' hx.ne', abs_div, abs_of_pos hx, div_lt_iff₀ hx]
    apply abs_lt.mpr
    constructor
    · nlinarith [hn M, hn (x*u)]
    · nlinarith [hn M, hn (x*u), mul_nonneg hc (mul_nonneg hx.le hu.1), mul_nonneg hc hM₀.le]

variable {b : ℕ} (U : History b) (hb : 0 < b) {μ σ : ℝ}

lemma passage_log_ratio :
    Tendsto (fun y => L U (passage U hb y) / y) atTop (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => 1 + Real.log (1+b) / y) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := Real.log (1+b))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact (one_le_div hy).mpr (passage_spec U hb y).le
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [show (1:ℝ) + Real.log (1+b) / y = (y + Real.log (1+b)) / y by
      rw [add_div, div_self hy.ne'], div_le_div_iff_of_pos_right hy]
    linarith [(overshoot U hb hy.le).2]

lemma passage_sqrt_ratio (hμ : 0 < μ)
    (hl : Tendsto (fun n : ℕ => L U n / Real.sqrt n) atTop (𝓝 μ)) :
    Tendsto (fun y => Real.sqrt (passage U hb y) / y) atTop (𝓝 (1/μ)) := by
  have h := (passage_log_ratio U hb).div (hl.comp (passage_tendsto U hb)) hμ.ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hp : 0 < L U (passage U hb y) := hy.trans (passage_spec U hb y)
  change L U (passage U hb y) / y / (L U (passage U hb y) / Real.sqrt (passage U hb y)) =
    Real.sqrt (passage U hb y) / y
  rw [div_div_div_comm, div_self hp.ne', one_div, inv_div]

/-- (7.5) follows pathwise from (1.5), at every positive limiting drift. -/
theorem passage_strong_law (hμ : 0 < μ)
    (hl : Tendsto (fun n : ℕ => L U n / Real.sqrt n) atTop (𝓝 μ)) :
    Tendsto (fun y => (passage U hb y : ℝ) / y^2) atTop (𝓝 (1/μ^2)) := by
  have h := (passage_sqrt_ratio U hb hμ hl).pow 2
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow] using h

/-- Uniform inversion (7.9), including the endpoint u=0. -/
theorem passage_uniform_scale (hμ : 0 < μ)
    (hl : Tendsto (fun n : ℕ => L U n / Real.sqrt n) atTop (𝓝 μ)) :
    TendstoUniformlyOn (fun y u => Real.sqrt (passage U hb (y*u)) / (y/μ))
      (fun u => u) atTop (Set.Icc 0 1) := by
  have h : TendstoUniformlyOn (fun y u => μ * Real.sqrt (passage U hb (y*u)) / y)
      (fun u => (1:ℝ)*u) atTop (Set.Icc 0 1) := by
    apply uniform_dilation (f := fun y => μ * Real.sqrt (passage U hb y)) _ _ zero_le_one
    · have ht := (tendsto_const_nhds (x := μ)).mul (passage_sqrt_ratio U hb hμ hl)
      simpa only [← mul_div_assoc, mul_one, div_self hμ.ne'] using ht
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast passage_mono U hb hxy)) hμ.le
    · intro x
      positivity
  simpa only [one_mul, div_div_eq_mul_div, mul_comm μ] using h

def invClock (μ a u : ℝ) := Real.sqrt (passage U hb (μ*a*u)) / a

def forward (μ σ a s : ℝ) :=
  (L U ⌊a^2 * s^2⌋₊ - μ*a*s) / (σ * Real.sqrt a)

def arrival (μ σ a u : ℝ) :=
  μ * ((passage U hb (μ*a*u) : ℝ) - a^2 * u^2) / (2*σ*a*Real.sqrt a)

lemma invClock_cancel {a u : ℝ} (ha : 0 < a) :
    a^2 * (invClock U hb μ a u)^2 = passage U hb (μ*a*u) := by
  rw [invClock, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

lemma forward_at_invClock {a u : ℝ} (ha : 0 < a) :
    forward U μ σ a (invClock U hb μ a u) =
      (L U (passage U hb (μ*a*u)) - μ*a*invClock U hb μ a u) / (σ * Real.sqrt a) := by
  unfold forward
  rw [invClock_cancel _ _ ha, Nat.floor_natCast]

lemma invClock_identity {a u : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    μ * Real.sqrt a / σ * (invClock U hb μ a u - u) =
      (L U (passage U hb (μ*a*u)) - μ*a*u) / (σ * Real.sqrt a) -
        forward U μ σ a (invClock U hb μ a u) := by
  rw [forward_at_invClock _ _ ha]
  have hs := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [congrArg (fun t => μ * t * (invClock U hb μ a u - u))
    (Real.sq_sqrt ha.le)]

/-- Exact pathwise identity behind (7.18)–(7.20), before bounding overshoot. -/
lemma arrival_identity {a u : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    arrival U hb μ σ a u =
      ((invClock U hb μ a u + u) / 2) *
        ((L U (passage U hb (μ*a*u)) - μ*a*u) / (σ * Real.sqrt a) -
          forward U μ σ a (invClock U hb μ a u)) := by
  rw [← invClock_identity U hb ha hσ, arrival, ← invClock_cancel _ _ ha]
  have hs := Real.sqrt_pos.mpr ha
  field_simp
  ring_nf
  simp only [Real.sq_sqrt ha.le]
  ring

lemma arrival_normalization {a u : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hσ : 0 < σ) :
    arrival U hb μ σ a u =
      ((passage U hb (μ*a*u) : ℝ) - (μ*a*u/μ)^2) /
        (2*σ*(μ*a)*Real.sqrt (μ*a) / (μ^2 * Real.sqrt μ)) := by
  rw [arrival, Real.sqrt_mul hμ.le]
  have hs := Real.sqrt_pos.mpr ha
  have ht := Real.sqrt_pos.mpr hμ
  field_simp
  ring

/-- A bound on the forward fluctuation at 2 controls *all* inverse times. -/
lemma invClock_le_two {a u : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hσ : 0 < σ)
    (hu : u ≤ 1)
    (h : -(μ*a) / (σ * Real.sqrt a) < forward U μ σ a 2) :
    invClock U hb μ a u ≤ 2 := by
  have hs := Real.sqrt_pos.mpr ha
  unfold forward at h
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h
  have hp : passage U hb (μ*a*u) ≤ ⌊a^2 * (2:ℝ)^2⌋₊ := by
    apply (passage_le_iff _ _).mpr
    nlinarith [mul_le_of_le_one_right (mul_pos hμ ha).le hu]
  have hc : (passage U hb (μ*a*u) : ℝ) ≤ a^2 * (2:ℝ)^2 :=
    le_trans (by exact_mod_cast hp) (Nat.floor_le (by positivity))
  rw [invClock, div_le_iff₀ ha, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith⟩

end
end FirstBatch.IV
