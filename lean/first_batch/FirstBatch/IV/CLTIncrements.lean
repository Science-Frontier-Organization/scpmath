import FirstBatch.IV.CLTScalar

/-! # IV §4.3. Nonstationary prefix increments and crossing defects -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {a b k n M : ℕ} {μ v : ℝ}

def prefixValue (μ : ℝ) (M : ℕ) (S : Config) (i : ℕ) := pre M i S - μ * i

def lost (M a b : ℕ) (S : Config) := defect M a (S ∩ window 0 (b*M))

lemma prefix_zero (μ : ℝ) (M : ℕ) (S : Config) : prefixValue μ M S 0 = 0 := by
  simp [prefixValue,pre,window_empty,F_empty]

lemma lost_nonneg (M a b : ℕ) (S : Config) : 0 ≤ lost M a b S :=
  cutDefect_nonneg _ _ _

lemma prefix_split (hab : a ≤ b) (μ : ℝ) (M : ℕ) (S : Config) :
    prefixValue μ M S b - prefixValue μ M S a =
      (F (S ∩ window (a*M) (b*M)) - μ * (↑(b-a:ℕ):ℝ)) + lost M a b S := by
  unfold prefixValue pre lost defect
  rw [defect_eq (inter_subset_right : S ∩ window 0 (b*M) ⊆ window 0 (b*M)),
    inter_assoc,inter_eq_right.mpr (window_mono le_rfl (Nat.mul_le_mul_right M hab)),
    inter_assoc,inter_eq_right.mpr (window_mono (Nat.zero_le _) le_rfl),Nat.cast_sub hab]
  ring

lemma lost_avg (hM : 0 < M) (a : ℕ) (hb : b ≤ n) :
    (law M n).avg (lost M a b) ≤ 129 := by
  have h := avg_bits_restrict (base M)
    (window_mono (le_refl 0) (Nat.mul_le_mul_right M hb)) (defect M a)
  exact h.trans_le (defect_mean_le (base_regular hM) _ _ _)

lemma lost_fourth (hM : 0 < M) (a : ℕ) (hb : b ≤ n) :
    (law M n).avg (fun S => |lost M a b S|^4) ≤ 4^4 * 129 := by
  simp only [abs_of_nonneg (lost_nonneg ..)]
  have h := avg_bits_restrict (base M)
    (window_mono (le_refl 0) (Nat.mul_le_mul_right M hb)) (fun S => defect M a S ^ 4)
  refine h.trans_le ?_
  simpa only [defect,Nat.cast_ofNat] using
    defect_moment (base_regular hM) 0 (a*M) (b*M) 4

lemma segment_law (M : ℕ) (hab : a ≤ b) (hb : b ≤ n) (g : ℝ → ℝ) :
    (law M n).avg (fun S => g (F (S ∩ window (a*M) (b*M)))) =
      (law M (b-a)).avg (fun S => g (F S)) := by
  refine (avg_bits_restrict (base M) (window_mono (Nat.zero_le _) (Nat.mul_le_mul_right M hb))
    (fun S => g (F S))).trans ?_
  have h := avg_F_shift M a (b-a) g
  rw [Nat.add_sub_of_le hab] at h
  exact h

lemma centered_fourth (h : Absolute μ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ k : ℕ, 0 < k → k^3 ≤ M →
      (law M k).avg (fun S => |F S - μ*k|^4) ≤ C*(k:ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := centered_even_moments 2
  refine ⟨2^4*(A+537^4),by positivity,fun M hM k hk hd => ?_⟩
  have h₁ : (law M k).avg (fun S => |F S - mean M k|^4) ≤ A*(k:ℝ)^2 := ha M hM k hk
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.meanApprox k M hM hd) 4
  have h₃ : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hk)
  calc
    _ ≤ (law M k).avg (fun S => 2^4 * (|F S - mean M k|^4 + |mean M k - μ*k|^4)) := by
      apply FiniteLaw.avg_mono
      intro S _
      have hz := abs_add_pow_le (F S - mean M k) (mean M k - μ*k) 4
      rwa [sub_add_sub_cancel] at hz
    _ ≤ _ := by
      rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,FiniteLaw.avg_const]
      linarith

/-- Uniform fourth moment for an actual prefix difference. No stationarity of
the process of prefix values is assumed. -/
theorem increment_fourth (h : Absolute μ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M n : ℕ, 0 < M → n^3 ≤ M → ∀ a k : ℕ, a+k ≤ n →
      (law M n).avg (fun S => |prefixValue μ M S (a+k) - prefixValue μ M S a|^4)
        ≤ C*(k:ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := centered_fourth h
  refine ⟨2^4*(A+4^4*129),by positivity,fun M n hM hd a k hk => ?_⟩
  rcases eq_or_ne k 0 with rfl|hk'
  · simp
  have h₁ : (law M n).avg (fun S => |F (S ∩ window (a*M) ((a+k)*M)) - μ*k|^4) ≤
      A*(k:ℝ)^2 := by
    rw [segment_law M (Nat.le_add_right a k) hk (fun x => |x-μ*k|^4),Nat.add_sub_cancel_left]
    exact ha M hM k (Nat.pos_of_ne_zero hk') ((Nat.pow_le_pow_left (by omega : k ≤ n) 3).trans hd)
  have h₂ := lost_fourth hM a hk
  have h₃ : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hk')
  calc
    _ ≤ (law M n).avg (fun S => 2^4 * (|F (S ∩ window (a*M) ((a+k)*M)) - μ*k|^4 +
        |lost M a (a+k) S|^4)) := by
      apply FiniteLaw.avg_mono
      intro S _
      rw [prefix_split (Nat.le_add_right a k),Nat.add_sub_cancel_left]
      exact abs_add_pow_le _ _ _
    _ ≤ _ := by
      rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add]
      linarith


end
end FirstBatch.IV.Grid
