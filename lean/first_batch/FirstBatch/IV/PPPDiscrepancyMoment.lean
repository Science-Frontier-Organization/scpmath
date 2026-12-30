import FirstBatch.IV.PPPDiscrepancyShift
import Mathlib.Probability.Integration

/-! # Products of Poisson counts (Appendix A.4) and repeated hits -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℕ} {u v : ℝ≥0} {k : ℕ} {w : ℝ}

def productConst (k : ℕ) : ℝ := momentConst k ^ 2

lemma productConst_nonneg (k : ℕ) : 0 ≤ productConst k := sq_nonneg _

def collisionConst (k : ℕ) : ℝ :=
  2^(2*k-2) * (momentConst (2*k-2) + 2^(2*k-2))

lemma collisionConst_nonneg (k : ℕ) : 0 ≤ collisionConst k := by
  have h := momentConst_nonneg (2*k-2)
  unfold collisionConst
  positivity

lemma pullback_bound {μ : Measure ℕ} {f : ℕ → ℝ} {c : ℝ}
    (mU : Measurable U) (hU : P.map U = μ)
    (hi : Integrable f μ) (he : (∫ n, f n ∂μ) ≤ c) :
    Integrable (fun ω => f (U ω)) P ∧ (∫ ω, f (U ω) ∂P) ≤ c := by
  subst μ
  have mf := (measurable_of_countable f).aestronglyMeasurable (μ := P.map U)
  refine ⟨(integrable_map_measure mf mU.aemeasurable).mp hi,?_⟩
  rwa [← integral_map mU.aemeasurable mf]

theorem poisson_power_bound (mU : Measurable U) (hU : P.map U = poissonMeasure u)
    (hu : (u:ℝ) ≤ w) (hk : 0 < k) :
    Integrable (fun ω => (U ω : ℝ)^k) P ∧ (∫ ω, (U ω : ℝ)^k ∂P) ≤
      momentConst k * w * (1+w)^(k-1) := by
  obtain ⟨hi,_,he⟩ := poisson_power u k
  apply pullback_bound mU hU hi
  refine (he hk).trans ?_
  have hn := momentConst_nonneg k
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hn)
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    (mul_nonneg hn (u.coe_nonneg.trans hu))

/-- Equation (A.5) for arbitrary independent variables with the specified laws. -/
theorem poisson_product_bound (mU : Measurable U) (mV : Measurable V)
    (hU : P.map U = poissonMeasure u) (hV : P.map V = poissonMeasure v)
    (hUV : IndepFun U V P) (hu : (u:ℝ) ≤ w) (hv : (v:ℝ) ≤ w) (hk : 0 < k) :
    Integrable (fun ω => ((U ω : ℝ) * (V ω : ℝ))^k) P ∧
    (∫ ω, ((U ω : ℝ) * (V ω : ℝ))^k ∂P) ≤ productConst k * w^2 * (1+w)^(2*k-2) := by
  obtain ⟨iU,eU⟩ := poisson_power_bound mU hU hu hk
  obtain ⟨iV,eV⟩ := poisson_power_bound mV hV hv hk
  have hm := measurable_of_countable (fun n : ℕ => (n:ℝ)^k)
  have h := hUV.comp hm hm
  simp only [mul_pow]
  refine ⟨h.integrable_mul iU iV,(h.integral_mul_of_integrable iU iV).le.trans ?_⟩
  have hn := momentConst_nonneg k
  have hw := u.coe_nonneg.trans hu
  refine (mul_le_mul eU eV (integral_nonneg (fun _ => by positivity)) (by positivity)).trans_eq ?_
  rw [show 2*k-2 = (k-1)+(k-1) by omega,pow_add,productConst]
  ring

lemma poisson_collision_aux (u : ℝ≥0) (hk : 0 < k) :
    Integrable (fun n : ℕ => ((n:ℝ) * ((n:ℝ)-1))^k) (poissonMeasure u) ∧
    (∫ n : ℕ, ((n:ℝ) * ((n:ℝ)-1))^k ∂poissonMeasure u) ≤
      collisionConst k * (u:ℝ)^2 * (1+(u:ℝ))^(2*k-2) := by
  let f := fun n : ℕ => (((n:ℝ)+2) * (n+1))^(k-1)
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hb (n : ℕ) : f n ≤ ((n:ℝ)+2)^(2*k-2) := by
    rw [show 2*k-2 = 2*(k-1) by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
  obtain ⟨hi,he,_⟩ := poisson_power u (2*k-2)
  obtain ⟨hi',he'⟩ := shifted_power_bound (show (0:ℝ) ≤ 2 by norm_num) hi he
  have hif : Integrable f (poissonMeasure u) := by
    refine hi'.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (hf n)]
    exact hb n
  have h := poisson_shift_two u hf hif
  have heq (n : ℕ) : (n:ℝ) * ((n:ℝ)-1) * f (n-2) = ((n:ℝ)*((n:ℝ)-1))^k := by
    by_cases hn : 2 ≤ n
    · unfold f
      rw [Nat.cast_sub hn,Nat.cast_ofNat,sub_add_cancel,show (n:ℝ)-2+1 = n-1 by ring,
        ← pow_succ',Nat.sub_add_cancel hk]
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [zero_pow hk.ne']
  simp only [heq] at h
  refine ⟨h.1,h.2.le.trans ?_⟩
  rw [mul_comm (collisionConst _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((integral_mono hif hi' hb).trans he') (sq_nonneg _)

/-- The same quadratic prefactor for ordered collisions within one cell. -/
theorem poisson_collision_bound (mU : Measurable U) (hU : P.map U = poissonMeasure u)
    (hu : (u:ℝ) ≤ w) (hk : 0 < k) :
    Integrable (fun ω => ((U ω : ℝ) * ((U ω : ℝ)-1))^k) P ∧
    (∫ ω, ((U ω : ℝ) * ((U ω : ℝ)-1))^k ∂P) ≤
      collisionConst k * w^2 * (1+w)^(2*k-2) := by
  obtain ⟨hi,he⟩ := poisson_collision_aux u hk
  apply pullback_bound mU hU hi
  have hn := collisionConst_nonneg k
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.coe_nonneg hu _) hn)
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity))

end
end FirstBatch.IV.Poisson.PPP
