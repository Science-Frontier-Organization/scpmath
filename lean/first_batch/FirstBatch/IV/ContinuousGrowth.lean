import FirstBatch.IV.ContinuousRecurrence
import FirstBatch.IV.DirectRates

/-! # Closing the continuous centered-moment induction

This argument proceeds directly on the real-time process. The induction
uses moments of order k-2 in (3.27), and its base case uses only the
variance recursion and a bounded-window raw moment estimate.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s t C D : ℝ} {k p : ℕ}

def localConstant (k : ℕ) : ℝ := 2^k * ((4+(k:ℝ))^k + 5^k)

lemma local_nonneg (k : ℕ) : 0 ≤ localConstant k := by unfold localConstant; positivity

lemma Process.local_moment (h : Process P A volume) (ht : t ≤ 2) (k : ℕ) :
    centerM P A t k ≤ localConstant k := by
  have hc : ⌈t⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa)
  have hc' : (⌈t⌉₊:ℝ)^2 ≤ 4 := by
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc : (⌈t⌉₊:ℝ) ≤ 2) 2).trans
      (by norm_num)
  have hm : |∫ ω, F A ω t ∂P| ≤ 5 := by
    rw [abs_of_nonneg (integral_nonneg fun _ => F_nonneg _ _ _)]
    have hu := (h.integrable_F_pow t 1).2
    simp only [pow_one,Nat.cast_one] at hu
    linarith
  have hu := (sub_power (h.F_coord t) (h.integrable_F_pow t k).1
    (∫ ω, F A ω t ∂P)).2
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add ?_
    (pow_le_pow_left₀ (abs_nonneg _) hm k)) (by positivity))
  simp only [absoluteMoment,abs_of_nonneg (F_nonneg _ _ _)]
  exact (h.integrable_F_pow t k).2.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add hc' le_rfl) k)

lemma step_scale (ht : 0 ≤ t) (hp : 2 ≤ p) :
    4 * Real.sqrt (t/2) ^ (2*p) ≤ Real.sqrt t ^ (2*p) := by
  rw [pow_mul,Real.sq_sqrt (by positivity),pow_mul,Real.sq_sqrt ht,div_pow,
    ← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 4]
  have h₁ : (2:ℝ)^2 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp
  exact mul_le_mul_of_nonneg_left (by norm_num at h₁; exact h₁) (by positivity)

private lemma absorb_step {z a b c d : ℝ} (hz : z ≤ 2*(1+1/4)*a + d)
    (ha : a ≤ b) (hb : 4*b ≤ c) (hd : 4*d ≤ c) (hc : 0 ≤ c) : z ≤ c := by
  linarith

lemma Process.close_recurrence (h : Process P A volume) (hp : 2 ≤ p) (hD : 0 ≤ D)
    (hd : ∀ t : ℝ, 2 ≤ t → centerM P A t (2*p) ≤
      2*(1+(1:ℝ)/4)*centerM P A (t/2) (2*p) + D*Real.sqrt t ^ (2*p)) :
    growth P A (2*p) (localConstant (2*p) + 4*D) := by
  let C := localConstant (2*p) + 4*D
  have hC : 0 ≤ C := add_nonneg (local_nonneg _) (by positivity)
  have hx (n : ℕ) : ∀ t : ℝ, 1 ≤ t → t ≤ 2^n → centerM P A t (2*p) ≤
      C*Real.sqrt t ^ (2*p) := by
    induction n with
    | zero =>
      intro t ht hu
      rw [pow_zero] at hu
      obtain rfl := le_antisymm hu ht
      simp only [Real.sqrt_one,one_pow,mul_one]
      exact (h.local_moment (by norm_num : (1:ℝ) ≤ 2) _).trans
        (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro t ht hu
      have hh := zero_le_one.trans ht
      rcases le_total t 2 with ht'|ht'
      · have hs : 1 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) hh).mpr (by simpa)
        exact (h.local_moment ht' _).trans ((le_add_of_nonneg_right
          (by positivity : 0 ≤ 4*D)).trans (le_mul_of_one_le_right hC (one_le_pow₀ hs)))
      · rw [pow_succ] at hu
        have hv := ih (t/2) (by linarith) (by linarith)
        have he := mul_le_mul_of_nonneg_left (step_scale hh hp) hC
        have hy : 4*D ≤ C := le_add_of_nonneg_left (local_nonneg _)
        have hz := mul_le_mul_of_nonneg_right hy
          (show 0 ≤ Real.sqrt t ^ (2*p) by positivity)
        rw [mul_left_comm C 4] at he
        rw [mul_assoc] at hz
        exact absorb_step (hd t ht') hv he hz (by positivity)
  intro t ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (show (1:ℝ) < 2 by norm_num)
  exact hx n _ ht hn.le

theorem Process.even_growth (h : Process P A volume) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ growth P A (2*p) C := by
  induction p with
  | zero =>
    refine ⟨1,zero_le_one,fun t _ => ?_⟩
    simp [centerM,absoluteMoment,measureReal_def]
  | succ p ih =>
    by_cases hp : p = 0
    · subst p
      refine ⟨8712,by norm_num,fun t ht => ?_⟩
      have ht' := zero_le_one.trans ht
      have he : centerM P A t 2 = V P A t := by
        rw [V,variance_eq_integral (h.F_coord t)]
        simp only [centerM,absoluteMoment,centered,front,sq_abs]
      rw [show 2*(0+1) = 2 by decide,he,Real.sq_sqrt ht']
      linarith [h.global_var ht']
    · obtain ⟨C,hC,hc⟩ := ih
      have hk : 4 ≤ 2*(p+1) := by omega
      have hu : growth P A (2*(p+1)-2) C := by rwa [show 2*(p+1)-2 = 2*p by omega]
      obtain ⟨D,hD,hd⟩ := h.recurrence (even_two_mul _) hk hC hu (by norm_num : (0:ℝ)<1/4)
      exact ⟨_,add_nonneg (local_nonneg _) (by positivity),h.close_recurrence (by omega) hD hd⟩

theorem Process.continuous_lemma32 (h : Process P A volume) :
    ∃ μ v : ℝ, 0 < μ ∧ 0 ≤ v ∧ Rates P A μ v ∧
      (∀ t : ℝ, 1 ≤ t → 0 ≤ μ*t - m P A t ∧ μ*t - m P A t ≤ 129 ∧
        |V P A t - v*t| ≤ 21000 * Real.sqrt t) ∧
      ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
        Integrable (fun ω => |F A ω t - m P A t|^(2*p)) P ∧
        (∫ ω, |F A ω t - m P A t|^(2*p) ∂P) ≤ C*t^p := by
  obtain ⟨μ,v,hμ,hv,hr⟩ := h.direct_rates
  refine ⟨μ,v,hμ,hv,hr,fun t ht => ?_,fun p => ?_⟩
  · have he := h.mean_sharp hr (zero_lt_one.trans_le ht)
    exact ⟨he.1,he.2,h.variance_sharp hr ht⟩
  · obtain ⟨C,hC,hc⟩ := h.even_growth p
    refine ⟨C,hC,fun t ht => ⟨pow_integrable_abs (h.front_power _ _),?_⟩⟩
    have he := hc t ht
    rw [pow_mul,Real.sq_sqrt (zero_le_one.trans ht)] at he
    exact he

end
end FirstBatch.IV.Poisson
