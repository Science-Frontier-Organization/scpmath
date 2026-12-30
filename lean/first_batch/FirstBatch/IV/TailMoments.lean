import FirstBatch.IV.PassageTails
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Tail estimates and moments of the passage process

Integer shells give a direct alternative to (A.7). The horizon for a
fixed level only enters in the integrability proof. The resulting bound
is independent of the horizon.
-/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section

def zetaTwo : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2

lemma zetaTwo_nonneg : 0 ≤ zetaTwo := tsum_nonneg fun _ => by positivity

lemma tail_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {C : ℝ}
    (p : ℕ) (hX : Measurable X) (hC : 0 ≤ C)
    (hN : ∃ N : ℕ, ∀ ω, |X ω| ≤ N)
    (h : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ |X ω|} ≤ C / x^(p+2)) :
    (∫ ω, |X ω|^p ∂P) ≤ 1 + 2^p*C*zetaTwo := by
  obtain ⟨N,hN⟩ := hN
  let s : ℕ → Set Ω := fun n => {ω | (n:ℝ) ≤ |X ω|}
  let f : ℕ → Ω → ℝ := fun n => (s n).indicator (fun _ => ((n:ℝ)+1)^p)
  have hs (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hX)
  have hi (n : ℕ) (hn : n ∈ Icc 1 N) : Integrable (f n) P :=
    (integrable_const _).indicator (hs n)
  have hn (n : ℕ) (ω : Ω) : 0 ≤ f n ω :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hd (ω : Ω) : |X ω|^p ≤ 1 + ∑ n ∈ Icc 1 N, f n ω := by
    by_cases hω : 1 ≤ |X ω|
    · let k := ⌊|X ω|⌋₊
      have hk : k ∈ Icc 1 N :=
        mem_Icc.mpr ⟨Nat.le_floor (by simpa using hω), Nat.floor_le_of_le (hN ω)⟩
      have ht : ω ∈ s k := Nat.floor_le (abs_nonneg (X ω))
      have hsum := single_le_sum (f := fun n => f n ω) (fun n _ => hn n ω) hk
      have he : f k ω = ((k:ℝ)+1)^p := Set.indicator_of_mem ht _
      have hu : |X ω|^p ≤ ((k:ℝ)+1)^p := pow_le_pow_left₀
        (abs_nonneg _) (Nat.lt_floor_add_one _).le _
      linarith
    · exact le_add_of_le_of_nonneg
        (pow_le_one₀ (abs_nonneg _) (le_of_not_ge hω)) (sum_nonneg fun n _ => hn n ω)
  have hd' : (∫ ω, |X ω|^p ∂P) ≤ (∫ ω, (1:ℝ) + ∑ n ∈ Icc 1 N, f n ω ∂P) :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      ((integrable_const _).add (integrable_finset_sum _ hi)) (ae_of_all _ hd)
  rw [integral_add (integrable_const _) (integrable_finset_sum _ hi), integral_const,
    measureReal_univ_eq_one, one_smul, integral_finset_sum _ hi] at hd'
  apply hd'.trans
  apply add_le_add_left
  have hz : (∑ n ∈ Icc 1 N, 1/(n:ℝ)^2) ≤ zetaTwo :=
    Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2^p*C))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn'
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn').1
  have hn₀ : (0:ℝ) < n := by linarith
  rw [show (∫ ω, f n ω ∂P) = P.real (s n) * ((n:ℝ)+1)^p from
    integral_indicator_const _ (hs n)]
  apply (mul_le_mul (h n hn₁)
    (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n) p)
    (by positivity) (by positivity)).trans_eq
  rw [pow_add, mul_pow]
  field_simp
  ring

lemma finite_nat_bound {Ω : Type*} (X : Ω → ℕ) (f : ℕ → ℝ)
    {N : ℕ} (h : ∀ ω, X ω ≤ N) : ∃ K : ℕ, ∀ ω, |f (X ω)| ≤ K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (∑ k ∈ range (N+1), |f k|)
  refine ⟨K,fun ω => le_trans ?_ hK.le⟩
  exact single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le (h ω)))

variable {b : ℕ} (hb : 0 < b) {μ σ : ℝ}

lemma passage_integrable (y : ℝ) (f : ℕ → ℝ) :
    Integrable (fun ω : Sample b => f (passage (history ω) hb y)) (pointerLaw b) :=
  integrable_bounded_nat (measurable_passage hb y)
    (fun ω => passage_horizon hb (history ω) y) f

/-- Uniform moment assertion for the discrete logarithms, the input (7.23)
to the passage calculation. -/
def LogMomentBounds (b : ℕ) (μ σ : ℝ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n > 0, (∫ ω : Sample b,
    |mainPath (history ω) μ σ n 1|^p ∂pointerLaw b) ≤ C

lemma driftFluct_eq (hμ : 0 < μ) (hσ : 0 < σ) (U : History b) {n : ℕ} (hn : 0 < n) :
    driftFluct U μ n = σ/μ * mainPath U μ σ n 1 := by
  have hr := fourthRoot_pos (show (0:ℝ) < n by positivity)
  rw [driftFluct,mainPath_one]
  field_simp
  ring

lemma drift_moments (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n > 0,
      (∫ ω : Sample b, |driftFluct (history ω) μ n|^p ∂pointerLaw b) ≤ C := by
  obtain ⟨C,hC,hg⟩ := h p
  refine ⟨|σ/μ|^p * C, by positivity, ?_⟩
  intro n hn
  simp_rw [fun U : History b => driftFluct_eq hμ hσ U hn, abs_mul, mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hg n hn) (by positivity)

lemma passageFluct_moments (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ 4,
      (∫ ω : Sample b, |passageFluct (history ω) hb μ a|^p ∂pointerLaw b) ≤ C := by
  obtain ⟨C,hC,hg⟩ := drift_moments hμ hσ h (4*(p+2))
  let A := 2*(C*10000^(p+2))
  have hA : 0 ≤ A := by unfold A; positivity
  have hz := zetaTwo_nonneg
  refine ⟨1 + 2^p*A*zetaTwo, by positivity, ?_⟩
  intro a ha
  apply tail_moment_bound p _ hA _ (fun _ hx => passage_tail hb hμ ha hx hC hg)
  · exact (measurable_of_countable (fun n : ℕ => ((n:ℝ) - a^2)/(a*Real.sqrt a))).comp
      (measurable_passage hb (μ*a))
  · exact finite_nat_bound (fun ω : Sample b => passage (history ω) hb (μ*a))
      (fun n => ((n:ℝ) - a^2)/(a*Real.sqrt a)) (fun ω => passage_horizon hb _ _)

lemma arrival_one (U : History b) (a : ℝ) :
    arrival U hb μ σ a 1 = μ/(2*σ) * passageFluct U hb μ a := by
  simp only [arrival, passageFluct, one_pow, mul_one]
  rw [div_mul_div_comm, mul_assoc (2*σ) a]

/-- Uniform bounds for every fixed integer moment of (7.21) at one. -/
theorem arrival_moments (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ 4,
      (∫ ω : Sample b, |arrival (history ω) hb μ σ a 1|^p ∂pointerLaw b) ≤ C := by
  obtain ⟨C,hC,hg⟩ := passageFluct_moments hb hμ hσ h p
  refine ⟨|μ/(2*σ)|^p*C, by positivity, ?_⟩
  intro a ha
  simp_rw [arrival_one, abs_mul, mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hg _ ha) (by positivity)

end
end FirstBatch.IV
