import FirstBatch.IV.CLTGaussian
import FirstBatch.IV.ContinuousCov

/-! # The two limiting covariances and the raw crossing event

The first two Gaussian moments suffice. Polarizing the variance of a
Brownian increment also handles the diagonal and time zero.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FirstBatch.IV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : Ω → Trajectory} {T u v : ℝ}

namespace StandardBrownian

omit [IsProbabilityMeasure Q] in
theorem coord_memLp (h : StandardBrownian Q B T) (hu : u ∈ Set.Icc 0 T) :
    MemLp (fun ω => B ω u) 2 Q := by
  have hi : Integrable (fun x : ℝ => x^2) (Q.map (fun ω => B ω u)) := by
    rw [h.marginal hu]
    exact Grid.normal_integrable_pow u 2
  exact (memLp_two_iff_integrable_sq (h.coord u hu).aestronglyMeasurable).mpr
    (hi.comp_measurable (h.coord u hu))

theorem product_of_le (h : StandardBrownian Q B T) (hu : u ∈ Set.Icc 0 T)
    (hv : v ∈ Set.Icc 0 T) (hle : u ≤ v) :
    (∫ ω, B ω u * B ω v ∂Q) = u := by
  have hx := h.coord_memLp hu
  have hy := h.coord_memLp hv
  have h₁ := (gaussian_first_second (h.marginal hu)).2.trans (Real.coe_toNNReal _ hu.1)
  have h₂ := (gaussian_first_second (h.marginal hv)).2.trans (Real.coe_toNNReal _ hv.1)
  have hd := (gaussian_first_second (h.increments u v hu.1 hle hv.2)).2.trans
    (Real.coe_toNNReal _ (sub_nonneg.mpr hle))
  have hi : Integrable (fun ω => B ω u * B ω v) Q := hx.integrable_mul hy
  have e (ω : Ω) :
      (B ω v - B ω u)^2 = B ω u^2 + B ω v^2 - 2*(B ω u*B ω v) := by ring
  simp_rw [e] at hd
  have ht : Integrable (fun ω => B ω u^2 + B ω v^2) Q := hx.integrable_sq.add hy.integrable_sq
  rw [integral_sub ht (hi.const_mul 2),
    integral_add hx.integrable_sq hy.integrable_sq,integral_const_mul,h₁,h₂] at hd
  linarith

theorem covariance (h : StandardBrownian Q B T) (hu : u ∈ Set.Icc 0 T)
    (hv : v ∈ Set.Icc 0 T) :
    Poisson.cov Q (fun ω => B ω u) (fun ω => B ω v) = min u v := by
  rw [Poisson.cov,(gaussian_first_second (h.marginal hu)).1,zero_mul,sub_zero]
  rcases le_total u v with hle|hle
  · exact (h.product_of_le hu hv hle).trans (min_eq_left hle).symm
  · simp_rw [mul_comm (B _ u)]
    exact (h.product_of_le hv hu hle).trans (min_eq_right hle).symm

/-- The time-rescaled Brownian second moment in (7.13). -/
theorem equation713 (h : StandardBrownian Q B 1) (hu : u ∈ Set.Icc 0 2)
    (hv : v ∈ Set.Icc 0 2) :
    (∫ ω, doubleLimit (B ω) u * doubleLimit (B ω) v ∂Q) =
      2 * (∫ ω, B ω (u/2) * B ω (v/2) ∂Q) ∧
    (∫ ω, doubleLimit (B ω) u * doubleLimit (B ω) v ∂Q) = min u v := by
  constructor
  · have e (ω : Ω) : doubleLimit (B ω) u * doubleLimit (B ω) v =
        2*(B ω (u/2)*B ω (v/2)) := by
      rw [doubleLimit,doubleLimit,mul_mul_mul_comm,← sq,Real.sq_sqrt (by norm_num)]
    simp_rw [e,integral_const_mul]
  · have hh := h.double.covariance hu hv
    rw [Poisson.cov,(gaussian_first_second (h.double.marginal hu)).1,zero_mul,sub_zero] at hh
    exact hh

theorem sqrt_covariance (h : StandardBrownian Q B 1) (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) :
    Poisson.cov Q (fun ω => sqrtLimit (B ω) u) (fun ω => sqrtLimit (B ω) v) =
      Real.sqrt (min u v) := by
  have inside {x : ℝ} (hx : x ∈ Set.Icc 0 1) : Real.sqrt x ∈ Set.Icc 0 1 :=
    ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt hx.2⟩
  refine (h.covariance (inside hu) (inside hv)).trans ?_
  rcases le_total u v with hle|hle
  · rw [min_eq_left hle,min_eq_left (Real.sqrt_le_sqrt hle)]
  · rw [min_eq_right hle,min_eq_right (Real.sqrt_le_sqrt hle)]

/-- Equation (7.35) for the Brownian motion appearing in the inverse limit. -/
theorem equation735 (h : StandardBrownian Q B T) (hu : u ∈ Set.Icc 0 T)
    (hv : v ∈ Set.Icc 0 T) :
    Poisson.cov Q (fun ω => inverseLimit (B ω) u) (fun ω => inverseLimit (B ω) v) =
      u*v*min u v := by
  have e (ω : Ω) :
      inverseLimit (B ω) u * inverseLimit (B ω) v = u*v*(B ω u * B ω v) := by
    unfold inverseLimit
    ring
  rw [← h.covariance hu hv,Poisson.cov,Poisson.cov]
  simp_rw [e,inverseLimit,integral_const_mul]
  ring

theorem inverse_variance (h : StandardBrownian Q B T) (hu : u ∈ Set.Icc 0 T) :
    variance (fun ω => inverseLimit (B ω) u) Q = u^3 := by
  have hi : MemLp (fun ω => inverseLimit (B ω) u) 2 Q := (h.coord_memLp hu).const_mul _
  have e := h.equation735 hu hu
  rw [variance_def' hi]
  simp only [Poisson.cov,min_self,← sq] at e
  simp only [Pi.pow_apply]
  linarith

end StandardBrownian

/-- Section 7.5 uses the same strictly greater threshold on the raw scale. -/
theorem passage_exp_iff {b : ℕ} (U : History b) (hb : 0 < b) (y : ℝ) (n : ℕ) :
    passage U hb y ≤ n ↔ Real.exp y < (adder U n:ℝ) := by
  rw [passage_le_iff,L,Real.lt_log_iff_exp_lt (by exact_mod_cast adder_pos U n)]

end
end FirstBatch.IV
