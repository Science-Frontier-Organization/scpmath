import FirstBatch.IV.PPPCut
import FirstBatch.IV.WindowIndependent
import FirstBatch.IV.WindowTranslate

/-! # Section 4.1. Exact continuous-window decomposition

We number the isolated intervals from zero. Given j ≥ 1, the last
isolated interval is kept as the final remainder of the telescoping sum.
There are exactly j − 1 defects.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FirstBatch.IV.Poisson.Splits
noncomputable section

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {T d p : ℝ} {j : ℕ}

/-- F_{k+1} in (4.3). -/
def piece (A : ℕ → Ω → Cloud) (d : ℝ) (k : ℕ) (ω : Ω) :=
  logZ A ω (k*d) ((k+1:ℝ)*d)

/-- D_{k+1} in (4.6). -/
def split (A : ℕ → Ω → Cloud) (T d : ℝ) (k : ℕ) (ω : Ω) :=
  defect A ω (k*d) ((k+1:ℝ)*d) T

def error (A : ℕ → Ω → Cloud) (T d : ℝ) (j : ℕ) :=
  ∑ k ∈ range (j-1), split A T d k

/-- Equation (4.5). This identity is pointwise on the full sample space. -/
theorem equation45 (A : ℕ → Ω → Cloud) (ω : Ω) (hj : 0 < j) (hT : T = j*d) :
    F A ω T = (∑ k ∈ range j, piece A d k ω) + error A T d j ω := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let G (k : ℕ) := logZ A ω (k*d) T
  have he (k : ℕ) : piece A d k ω + split A T d k ω = G k - G (k+1) := by
    simp only [piece,split,defect,G,Nat.cast_succ]
    ring
  have hs : (∑ k ∈ range n, piece A d k ω) + (∑ k ∈ range n, split A T d k ω) =
      G 0 - G n := by
    rw [← sum_add_distrib]
    simp_rw [he]
    exact sum_range_sub' G n
  have h₀ : G 0 = F A ω T := by simp [G,F]
  have h₁ : G n = piece A d n ω := by rw [piece,← Nat.cast_succ,← hT]
  rw [h₀,h₁] at hs
  rw [sum_range_succ,error,Nat.succ_sub_one,Finset.sum_apply]
  linarith only [hs]

theorem error_eq (A : ℕ → Ω → Cloud) (hj : 0 < j) (hT : T = j*d) :
    error A T d j = fun ω => F A ω T - ∑ k ∈ range j, piece A d k ω := by
  funext ω
  rw [equation45 A ω hj hT]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure Plane}

theorem independent (h : Process P A ρ) (hr : Intensity ρ) (hd : 0 ≤ d) :
    iIndepFun (piece A d) P := by
  apply h.logZ_independent hr (fun k : ℕ => k*d) (fun k => (k+1:ℝ)*d)
  intro i k hik
  rcases lt_or_gt_of_ne hik with h₁|h₁
  · left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h₁) hd
  · right
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h₁) hd

theorem same_law (h : Process P A volume) (hd : 0 ≤ d) (k : ℕ) :
    IdentDistrib (piece A d k) (fun ω => F A ω d) P P := by
  unfold piece
  rw [add_mul,one_mul]
  exact h.logZ_shift h (by positivity) hd

lemma term (h : Process P A ρ) (hr : Intensity ρ)
    (hd : 0 ≤ d) (hT : T = j*d) (hp : 1 ≤ p) (k : ℕ) (hk : k ∈ range (j-1)) :
    MemLp (split A T d k) (ENNReal.ofReal p) P ∧
    eLpNorm (split A T d k) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (cutBound p) := by
  have h₁ : k+1 ≤ j := by rw [mem_range] at hk; omega
  refine h.lemma31 hr (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ k+1) hd) ?_ hp
  rw [hT]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) hd

/-- The finite-sum bound in (4.7), valid for any partition size,
including the zero-length windows and the empty sum. -/
theorem error_norm (h : Process P A ρ) (hr : Intensity ρ)
    (hd : 0 ≤ d) (hT : T = j*d) (hp : 1 ≤ p) :
    MemLp (error A T d j) (ENNReal.ofReal p) P ∧
    eLpNorm (error A T d j) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (((j-1:ℕ):ℝ)*cutBound p) := by
  have h₁ : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have ht := term h hr hd hT hp
  refine ⟨memLp_finset_sum' _ (fun k hk => (ht k hk).1),?_⟩
  unfold error
  refine (eLpNorm_sum_le (fun k hk => (ht k hk).1.1) h₁).trans ?_
  refine (sum_le_sum (fun k hk => (ht k hk).2)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

end
end FirstBatch.IV.Poisson.Splits
