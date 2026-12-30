import FirstBatch.IV.WindowMean
import FirstBatch.IV.WindowIndependent
import FirstBatch.IV.ContinuousCov

/-! # Independent adjacent windows and the variance defect, (3.19)–(3.24) -/

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {s t : ℝ}

def front (A : ℕ → Ω → Cloud) (s : ℝ) (ω : Ω) := F A ω s
def rear (A : ℕ → Ω → Cloud) (s t : ℝ) (ω : Ω) := logZ A ω s (s+t)
def joined (A : ℕ → Ω → Cloud) (s t : ℝ) := front A s + rear A s t
def residual (A : ℕ → Ω → Cloud) (s t : ℝ) (ω : Ω) := defect A ω 0 s (s+t)

theorem equation319 (A : ℕ → Ω → Cloud) (s t : ℝ) :
    front A (s+t) = joined A s t + residual A s t := by
  ext ω
  simp only [front,joined,rear,residual,defect,F,Pi.add_apply]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def centered (P : Measure Ω) (X : Ω → ℝ) (ω : Ω) := X ω - ∫ z, X z ∂P

theorem Process.equation320 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    centered P (front A (s+t)) = centered P (front A s) + centered P (rear A s t) +
      centered P (residual A s t) := by
  ext ω
  have he : (∫ ω, rear A s t ω ∂P) = m P A t := (h.logZ_shift h hs ht).integral_eq
  change F A ω (s+t) - m P A (s+t) =
    F A ω s - m P A s + (rear A s t ω - ∫ ω, rear A s t ω ∂P) +
    (residual A s t ω - ∫ ω, defect A ω 0 s (s+t) ∂P)
  rw [he,h.equation317 hs ht]
  unfold rear residual defect F
  ring

lemma Process.joined_square (h : Process P A volume) (hs : 0 ≤ s) (t : ℝ) :
    MemLp (joined A s t) 2 P :=
  (h.logZ_square le_rfl s).add (h.logZ_square hs (s+t))

lemma Process.residual_square (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    MemLp (residual A s t) 2 P := by
  have ht' := le_add_of_nonneg_right (a := s) ht
  exact (memLp_two_iff_integrable_sq
    (h.defect_measurable hs ht').aestronglyMeasurable).mpr
      (h.integrable_defect_pow intensity_volume hs ht' 2)

lemma Process.residual_var (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    variance (residual A s t) P ≤ 516 := by
  refine (variance_le_expectation_sq (h.residual_square hs ht).aestronglyMeasurable).trans ?_
  refine (h.defect_moment intensity_volume hs (le_add_of_nonneg_right ht) 2).trans ?_
  norm_num

lemma Process.joined_var (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    variance (joined A s t) P = V P A s + V P A t := by
  have hi : IndepFun (front A s) (rear A s t) P := h.logZ_indep intensity_volume le_rfl
  have h₁ : MemLp (front A s) 2 P := h.logZ_square le_rfl s
  have h₂ : MemLp (rear A s t) 2 P := h.logZ_square hs (s+t)
  exact (hi.variance_add h₁ h₂).trans
    (congrArg (_ + ·) (h.logZ_shift h hs ht).variance_eq)

theorem Process.sqrt_var_subadditive (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.sqrt (V P A (s+t)) ≤ Real.sqrt (V P A s + V P A t) + 23 := by
  change Real.sqrt (variance (front A (s+t)) P) ≤ _
  rw [equation319]
  refine (sqrt_variance_sum (h.joined_square hs t) (h.residual_square hs ht)).trans ?_
  rw [h.joined_var hs ht]
  exact add_le_add le_rfl (Real.sqrt_le_iff.mpr ⟨by norm_num,
    (h.residual_var hs ht).trans (by norm_num)⟩)

theorem Process.equation321 (h : Process P A volume) (ht : 0 ≤ t) :
    Real.sqrt (V P A t) ≤ Real.sqrt (2 * V P A (t/2)) + 23 := by
  have he := h.sqrt_var_subadditive (show 0 ≤ t/2 by positivity) (show 0 ≤ t/2 by positivity)
  rwa [add_halves,← two_mul] at he

theorem Process.equation322 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    V P A (s+t) - V P A s - V P A t =
      variance (residual A s t) P + 2*cov P (joined A s t) (residual A s t) := by
  change variance (front A (s+t)) P - _ - _ = _
  rw [equation319,variance_sum (h.joined_square hs t) (h.residual_square hs ht),h.joined_var hs ht]
  ring

lemma Process.short_var (h : Process P A volume) (ht : t ≤ 2) :
    V P A t ≤ 36 := by
  have hc : ⌈t⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa)
  have hc' : (⌈t⌉₊:ℝ)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _
  refine (variance_le_expectation_sq (h.F_coord t).aestronglyMeasurable).trans
    ((h.integrable_F_pow t 2).2.trans ?_)
  norm_num
  nlinarith [sq_nonneg (⌈t⌉₊:ℝ)]

/-- Iteration of (3.21), with no use of any asymptotic variance estimate. -/
lemma Process.dyadic_var (h : Process P A volume) (ht : 1 ≤ t) :
    Real.sqrt (V P A t) + 60 ≤ 66*Real.sqrt t := by
  have hu (n : ℕ) : ∀ x : ℝ, 1 ≤ x → x ≤ 2^n →
      Real.sqrt (V P A x) + 60 ≤ 66*Real.sqrt x := by
    induction n with
    | zero =>
      intro x hx hy
      have h₁ : Real.sqrt (V P A x) ≤ 6 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num,(h.short_var (by norm_num at hy; linarith)).trans
          (by norm_num)⟩
      have h₂ : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      linarith
    | succ n ih =>
      intro x hx hy
      rcases le_total x 2 with h'|h'
      · have h₁ : Real.sqrt (V P A x) ≤ 6 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num,(h.short_var h').trans (by norm_num)⟩
        have h₂ : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        linarith
      · rw [pow_succ] at hy
        have he := h.equation321 (zero_le_one.trans hx)
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at he
        have hh := mul_le_mul_of_nonneg_left (ih (x/2) (by linarith) (by linarith))
          (Real.sqrt_nonneg 2)
        have hs : Real.sqrt 2 * Real.sqrt (x/2) = Real.sqrt x := by
          rw [← Real.sqrt_mul (by norm_num),show 2*(x/2) = x by ring]
        have hl : 7/5 ≤ Real.sqrt (2:ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  exact hu n t ht hn.le

theorem Process.global_var (h : Process P A volume) (ht : 0 ≤ t) :
    V P A t ≤ 4356*(1+t) := by
  rcases le_total t 1 with ht'|ht'
  · exact (h.short_var (by linarith)).trans (by linarith)
  · have he := h.dyadic_var ht'
    have hu := pow_le_pow_left₀ (Real.sqrt_nonneg (V P A t))
      (show Real.sqrt (V P A t) ≤ 66*Real.sqrt t by linarith) 2
    rw [Real.sq_sqrt (show 0 ≤ V P A t from variance_nonneg _ _),mul_pow,Real.sq_sqrt ht] at hu
    linarith

theorem Process.equation323 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |cov P (joined A s t) (residual A s t)| ≤ 23*Real.sqrt (V P A s + V P A t) ∧
    |cov P (joined A s t) (residual A s t)| ≤ 2300*Real.sqrt (s+t+1) := by
  have hl := cov_bound (h.joined_square hs t) (h.residual_square hs ht)
  rw [h.joined_var hs ht,mul_comm] at hl
  have hu := hl.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
    ⟨(by norm_num : (0:ℝ) ≤ 23),(h.residual_var hs ht).trans (by norm_num)⟩)
      (Real.sqrt_nonneg _))
  refine ⟨hu,hu.trans ?_⟩
  have he : Real.sqrt (V P A s + V P A t) ≤ 100*Real.sqrt (s+t+1) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [h.global_var hs,h.global_var ht]⟩
  linarith

theorem Process.equation324 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |V P A (s+t) - V P A s - V P A t| ≤ 5200*Real.sqrt (s+t+1) := by
  rw [h.equation322 hs ht]
  have he : 1 ≤ Real.sqrt (s+t+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.equation323 hs ht).2
  constructor <;> linarith [h.residual_var hs ht,variance_nonneg (residual A s t) P]

end
end FirstBatch.IV.Poisson
