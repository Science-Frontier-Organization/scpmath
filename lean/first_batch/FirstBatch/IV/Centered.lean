import FirstBatch.IV.Expansion
import FirstBatch.IV.Rates

/-! # Uniform bounds on centered moments, finishing the mesh version of Lemma 3.2 -/

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n a b k : ℕ} {C : ℝ}

lemma balanced_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 2*y) (hyx : y ≤ 2*x) (hk : 4 ≤ k) :
    (Real.sqrt x)^k + (Real.sqrt y)^k ≤ (2/3)*(Real.sqrt (x+y))^k := by
  have h₁ (z : ℝ) (hz : 0 ≤ z) :
      (Real.sqrt z)^k = z^2 * (Real.sqrt z)^(k-4) := by
    have h₁' : (Real.sqrt z)^4 = z^2 := by
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hz]
    rw [← h₁',← pow_add,Nat.add_sub_of_le hk]
  rw [h₁ x hx,h₁ y hy,h₁ _ (add_nonneg hx hy)]
  calc
    _ ≤ x^2 * (Real.sqrt (x+y))^(k-4) + y^2 * (Real.sqrt (x+y))^(k-4) := by
      gcongr <;> linarith
    _ ≤ _ := by
      rw [← add_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hxy hx,mul_le_mul_of_nonneg_left hyx hy]

lemma absMoment_one (hM : 0 < M) (k : ℕ) : absMoment M 1 k ≤ 2^k * ((1+(k:ℝ))^k + 1) := by
  have h₁ : (law M 1).avg (fun S => |F S|^k) ≤ (1+(k:ℝ))^k := by
    simp only [abs_of_nonneg (F_nonneg _)]
    simpa using raw_moment hM 1 k
  have h₂ : mean M 1 ≤ 1 := by
    refine ((law M 1).avg_mono fun S _ => F_le_card S).trans ?_
    rw [law,avg_card]
    simpa using base_sum_le hM 1
  refine (FiniteLaw.avg_abs_pow_sub _ _ h₁ (mean M 1)).trans ?_
  rw [abs_of_nonneg (mean_nonneg M 1)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_one₀ (mean_nonneg _ _) h₂)) (by positivity)

private lemma absorb {D E : ℝ} (h : 6*E ≤ D) : 5*D/6 + E ≤ D := by linarith

lemma growth_step (hk : Even k) (hk' : 4 ≤ k) (h : Growth (k-2) C) (hC : 0 ≤ C) :
    ∃ D, 0 ≤ D ∧ Growth k D := by
  obtain ⟨B,hB,hp⟩ := power_perturb k
  let E := (5/4)*(2^k*(1+C)^2) + B*defectBound k
  have hE : 0 ≤ E := by have := defectBound_nonneg k; unfold E; positivity
  let D := 6*E + 2^k * ((1+(k:ℝ))^k + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,fun M hM n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n
      rw [Nat.cast_one,Real.sqrt_one,one_pow,mul_one]
      exact (absMoment_one hM k).trans (le_add_of_nonneg_left (by positivity))
    let a := n/2
    let b := n-a
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have he : n = a+b := by omega
    have h₂ := ih a (by omega) ha
    have h₃ := ih b (by omega) hb
    have h₄ := balanced_pow (by positivity : (0:ℝ) ≤ a) (by positivity : (0:ℝ) ≤ b)
      (by exact_mod_cast (show a ≤ 2*b by omega)) (by exact_mod_cast (show b ≤ 2*a by omega)) hk'
    rw [← Nat.cast_add] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ hD
    have h₆ : 6*E ≤ D := le_add_of_nonneg_right (by positivity)
    have h₇ := add_le_add h₂ h₃
    rw [← mul_add] at h₇
    rw [he]
    refine (step_moment hk hk' h hC hB hp hM ha hb).trans ?_
    change (5/4)*(absMoment M a k + absMoment M b k) +
      E * (Real.sqrt (↑(a+b:ℕ):ℝ))^k ≤ _
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h₇.trans h₅)
      (by norm_num : (0:ℝ) ≤ 5/4)) le_rfl) ?_
    rw [show (5/4:ℝ)*(D*(2/3*(Real.sqrt (↑(a+b:ℕ):ℝ))^k)) +
      E*(Real.sqrt (↑(a+b:ℕ):ℝ))^k =
      (5*D/6+E)*(Real.sqrt (↑(a+b:ℕ):ℝ))^k by ring]
    exact mul_le_mul_of_nonneg_right (absorb h₆) (by positivity)

theorem even_growth (hk : Even k) : ∃ C, 0 ≤ C ∧ Growth k C := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 4
    · interval_cases k
      · refine ⟨1,by norm_num,fun _ _ _ _ => ?_⟩
        simp [absMoment]
      · obtain ⟨l,hl⟩ := hk; omega
      · refine ⟨1000000,by norm_num,fun M hM n _ => ?_⟩
        rw [absMoment_two,Real.sq_sqrt (by positivity)]
        exact variance_linear hM n
      · obtain ⟨l,hl⟩ := hk; omega
    · have hk' : Even (k-2) := by
        obtain ⟨l,hl⟩ := hk
        exact ⟨l-1,by omega⟩
      obtain ⟨C,hC,hg⟩ := ih (k-2) (by omega) hk'
      exact growth_step hk (by omega) hg hC

lemma Growth.weaken (h : Growth k C) {j : ℕ} (hj : j ≤ k) : Growth j (1+C) := by
  intro M hM n hn
  have he : (law M n).avg (fun S => |(|fluct M n S|)|^k) ≤ C * (Real.sqrt n)^k := by
    simpa [absMoment] using h M hM n hn
  exact (le_abs_self _).trans (FiniteLaw.power_of_lower (law M n)
    (fun S => |fluct M n S|) (by positivity) hj he)

/-- Every integer order, simultaneously on all meshes. -/
theorem centered_moments (k : ℕ) : ∃ C, 0 ≤ C ∧ Growth k C := by
  obtain ⟨C,hC,h⟩ := even_growth (even_two_mul k)
  exact ⟨1+C,by positivity,h.weaken (by omega)⟩

theorem centered_even_moments (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ n : ℕ, 0 < n →
      (law M n).avg (fun S => |F S - mean M n|^(2*p)) ≤ C * (n:ℝ)^p := by
  obtain ⟨C,hC,h⟩ := even_growth (even_two_mul p)
  refine ⟨C,hC,fun M hM n hn => ?_⟩
  simpa only [absMoment,fluct,pow_mul,Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)]
    using h M hM n hn

end
end FirstBatch.IV.Grid
