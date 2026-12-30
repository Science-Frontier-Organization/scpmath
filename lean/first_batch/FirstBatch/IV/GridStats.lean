import FirstBatch.IV.CutMoment
import FirstBatch.IV.Monomials

/-! # Stationary splitting and variance estimates on the grid -/

open Finset
open scoped Classical

namespace FirstBatch.IV

noncomputable section

namespace FiniteLaw
variable {Ω Γ : Type*} {P : FiniteLaw Ω} {Q : FiniteLaw Γ} {X : Ω → ℝ} {Y : Γ → ℝ}

lemma var_of_law (h : ∀ f : ℝ → ℝ, P.avg (fun ω => f (X ω)) = Q.avg (fun γ => f (Y γ))) :
    P.var X = Q.var Y := by
  have he : P.avg X = Q.avg Y := h id
  rw [var_def,var_def,h (· ^ 2),he]

lemma var_congr {Z : Ω → ℝ} (h : ∀ ω ∈ P.atoms, X ω = Z ω) : P.var X = P.var Z :=
  var_of_law fun f => P.avg_congr fun ω hω => congrArg f (h ω hω)

end FiniteLaw

namespace Grid

variable {M n a b : ℕ}

/-- `n` denotes length in units of `M` cells. -/
def law (M n : ℕ) := bits (base M) (window 0 (n*M))
def mean (M n : ℕ) := (law M n).avg F
def variance (M n : ℕ) := (law M n).var F

def pre (M a : ℕ) (S : Config) := F (S ∩ window 0 (a*M))
def post (M a b : ℕ) (S : Config) := F (S ∩ window (a*M) ((a+b)*M))
def defect (M a : ℕ) (S : Config) := cutDefect arc S (2*(a*M))

lemma split_eq {S : Config} (h : S ∈ (law M (a+b)).atoms) :
    F S = pre M a S + post M a b S + defect M a S := by
  unfold pre post defect
  rw [defect_eq ((bits_atoms (base M)).mp h)]
  ring

lemma mean_nonneg (M n : ℕ) : 0 ≤ mean M n := FiniteLaw.avg_nonneg _ fun _ _ => F_nonneg _
lemma var_nonneg (M n : ℕ) : 0 ≤ variance M n := FiniteLaw.var_nonneg _ _

lemma avg_F_shift (M a b : ℕ) (f : ℝ → ℝ) :
    (bits (base M) (window (a*M) ((a+b)*M))).avg (fun S => f (F S)) =
      (law M b).avg (fun S => f (F S)) := by
  unfold law base
  rw [add_mul,avg_shift]
  simp only [F_shift]

lemma pre_law (M a b : ℕ) (f : ℝ → ℝ) :
    (law M (a+b)).avg (fun S => f (pre M a S)) = (law M a).avg (fun S => f (F S)) := by
  exact avg_bits_restrict _ (window_mono le_rfl (Nat.mul_le_mul_right M (Nat.le_add_right a b)))
    (fun S => f (F S))

lemma post_law (M a b : ℕ) (f : ℝ → ℝ) :
    (law M (a+b)).avg (fun S => f (post M a b S)) = (law M b).avg (fun S => f (F S)) := by
  refine Eq.trans ?_ (avg_F_shift M a b f)
  exact avg_bits_restrict _ (window_mono (Nat.zero_le _) le_rfl) (fun S => f (F S))

lemma split_independent (M a b : ℕ) (f g : ℝ → ℝ) :
    (law M (a+b)).avg (fun S => f (pre M a S) * g (post M a b S)) =
      (law M a).avg (fun S => f (F S)) * (law M b).avg (fun S => g (F S)) := by
  have h : window 0 (a*M) ∪ window (a*M) ((a+b)*M) ⊆ window 0 ((a+b)*M) :=
    union_subset (window_mono le_rfl (Nat.mul_le_mul_right M (Nat.le_add_right a b)))
      (window_mono (Nat.zero_le _) le_rfl)
  rw [← avg_F_shift M a b g]
  exact avg_bits_independent_of_subset _ (window_disjoint le_rfl) h
    (fun S => f (F S)) (fun S => g (F S))

lemma mean_split (M a b : ℕ) :
    mean M (a+b) - mean M a - mean M b = (law M (a+b)).avg (defect M a) := by
  have h : mean M (a+b) =
      (law M (a+b)).avg (fun S => pre M a S + post M a b S + defect M a S) :=
    FiniteLaw.avg_congr _ fun _ hs => split_eq hs
  have hp : (law M (a+b)).avg (pre M a) = mean M a := pre_law M a b id
  have hq : (law M (a+b)).avg (post M a b) = mean M b := post_law M a b id
  rw [h,FiniteLaw.avg_add,FiniteLaw.avg_add,hp,hq]
  ring

lemma mean_super (M a b : ℕ) : mean M a + mean M b ≤ mean M (a+b) := by
  have h : 0 ≤ (law M (a+b)).avg (defect M a) :=
    FiniteLaw.avg_nonneg _ fun _ _ => cutDefect_nonneg _ _ _
  linarith [mean_split M a b]

lemma mean_error (hM : 0 < M) (a b : ℕ) :
    |mean M (a+b) - mean M a - mean M b| ≤ 129 := by
  rw [abs_of_nonneg (by linarith [mean_super M a b]),mean_split]
  exact defect_mean_le (base_regular hM) 0 (a*M) ((a+b)*M)

lemma var_error (hM : 0 < M) (a b : ℕ) :
    |variance M (a+b) - variance M a - variance M b| ≤
      23^2 + 2*23*Real.sqrt (variance M a + variance M b) := by
  have h₁ : (law M (a+b)).var (pre M a) = variance M a :=
    FiniteLaw.var_of_law (pre_law M a b)
  have h₂ : (law M (a+b)).var (post M a b) = variance M b :=
    FiniteLaw.var_of_law (post_law M a b)
  have hi : (law M (a+b)).avg (fun S => pre M a S * post M a b S) =
      (law M (a+b)).avg (pre M a) * (law M (a+b)).avg (post M a b) := by
    have hp : (law M (a+b)).avg (pre M a) = mean M a := pre_law M a b id
    have hq : (law M (a+b)).avg (post M a b) = mean M b := post_law M a b id
    rw [hp,hq]
    exact split_independent M a b id id
  have he : variance M (a+b) =
      (law M (a+b)).var (fun S => pre M a S + post M a b S + defect M a S) :=
    FiniteLaw.var_congr fun _ hs => split_eq hs
  rw [he,← h₁,← h₂]
  exact FiniteLaw.dyadic_variance_error _ _ _ (defect M a) hi (by norm_num)
    ((defect_moment (base_regular hM) 0 (a*M) ((a+b)*M) 2).trans (by norm_num))

lemma F_le_card (S : Config) : F S ≤ S.card := by
  refine (logPacks_le _ _).trans ?_
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

lemma base_sum_le (hM : 0 < M) (n : ℕ) :
    ∑ i ∈ window 0 (n*M), (base M i:ℝ) ≤ (n:ℝ)^2 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ ∑ _i ∈ window 0 (n*M), 1/(M:ℝ)^2 :=
      sum_le_sum fun _ _ => occupiedProb_le (by positivity)
    _ = ((window 0 (n*M)).card:ℝ)/(M:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),← mul_pow]
      exact_mod_cast (show (window 0 (n*M)).card ≤ (n*M)^2 by simpa using window_card_le 0 (n*M))

lemma raw_moment (hM : 0 < M) (n k : ℕ) :
    (law M n).avg (fun S => (F S)^k) ≤ ((n:ℝ)^2 + k)^k := by
  refine le_trans (FiniteLaw.avg_mono _ fun S _ =>
    pow_le_pow_left₀ (F_nonneg S) (F_le_card S) k) ?_
  refine (card_moment _ _ _).trans ?_
  have hp : 0 ≤ ∑ i ∈ window 0 (n*M), (base M i:ℝ) :=
    sum_nonneg fun i _ => (base M i).property.1
  gcongr
  exact base_sum_le hM n

lemma var_one (hM : 0 < M) : variance M 1 ≤ 9 := by
  refine ((law M 1).var_le_second F).trans ?_
  exact (raw_moment hM 1 2).trans (by norm_num)

lemma F_empty : F ∅ = 0 := by simp [F,logPacks]

lemma avg_zero (M : ℕ) (f : Config → ℝ) : (law M 0).avg f = f ∅ := by
  simp [law,window,FiniteLaw.avg,bits,bitMass]

@[simp] lemma mean_zero (M : ℕ) : mean M 0 = 0 := by rw [mean,avg_zero,F_empty]
@[simp] lemma var_zero (M : ℕ) : variance M 0 = 0 := by
  rw [variance,FiniteLaw.var_def,avg_zero,avg_zero,F_empty]
  norm_num

end Grid
end
end FirstBatch.IV
