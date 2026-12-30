import FirstBatch.IV.CLTSmooth

/-! # IV §4.1. Exact two-block decomposition for bounded smooth tests -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {a b m M n : ℕ} {μ v K : ℝ} {f : ℝ → ℝ}

lemma split_pair (M a b : ℕ) (g : ℝ → ℝ → ℝ) :
    (law M (a+b)).avg (fun S => g (pre M a S) (post M a b S)) =
      (law M a).avg (fun S => (law M b).avg fun T => g (F S) (F T)) := by
  let A := window 0 (a*M)
  let B := window (a*M) ((a+b)*M)
  have hd : Disjoint A B := window_disjoint le_rfl
  have hs : A ∪ B ⊆ window 0 ((a+b)*M) :=
    union_subset (window_mono le_rfl (Nat.mul_le_mul_right M (Nat.le_add_right a b)))
      (window_mono (Nat.zero_le _) le_rfl)
  have e := avg_bits_restrict (base M) hs (fun S => g (F (S ∩ A)) (F (S ∩ B)))
  simp only [inter_assoc,inter_eq_right.mpr (show A ⊆ A ∪ B from subset_union_left),
    inter_eq_right.mpr (show B ⊆ A ∪ B from subset_union_right)] at e
  refine e.trans ?_
  rw [avg_bits_union _ hd]
  apply FiniteLaw.avg_congr
  intro S hS
  rw [← avg_F_shift M a b (g (F S))]
  apply FiniteLaw.avg_congr
  intro T hT
  have h₁ := (bits_atoms _).mp hS
  have h₂ := (bits_atoms _).mp hT
  rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr h₁,
    inter_eq_left.mpr h₂,disjoint_iff_inter_eq_empty.mp (hd.mono_left h₁),
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h₂),empty_union,union_empty]

/-- An isolated interval of length m, normalized at the full horizon n. -/
def scaled (μ v : ℝ) (n m : ℕ) (x : ℝ) := (x - μ * m) / Real.sqrt (v*n)

def windowAvg (f : ℝ → ℝ) (μ v : ℝ) (M n m : ℕ) (x : ℝ) :=
  (law M m).avg fun S => f (x + scaled μ v n m (F S))

def gaussAvg (f : ℝ → ℝ) (t x : ℝ) := ∫ z, f (x+z) ∂normal t

lemma gaussAvg_add (h : Test f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    (∫ z, gaussAvg f t (x+z) ∂normal s) = gaussAvg f (s+t) x := by
  have a := normal_convolution hs ht (fun z => f (x+z)) (h.smooth.continuous.comp
    (continuous_const.add continuous_id')) (fun _ => h.bounded _)
  simpa only [gaussAvg,add_assoc] using a

lemma gaussAvg_integrable (h : Test f) (s t x : ℝ) :
    Integrable (fun z => gaussAvg f t (x+z)) (normal s) := by
  have hi : Integrable (fun z : ℝ × ℝ => f (x+z.1+z.2)) ((normal s).prod (normal t)) :=
    h.integrable (by fun_prop)
  exact hi.integral_prod_left

lemma windowAvg_integrable (h : Test f) (μ v : ℝ) (M n m : ℕ) (s x : ℝ) :
    Integrable (fun z => windowAvg f μ v M n m (x+z)) (normal s) := by
  unfold windowAvg FiniteLaw.avg
  apply integrable_finset_sum
  intro S _
  exact (h.integrable (by fun_prop)).const_mul _

lemma interchange (h : Test f) (μ v : ℝ) (M n m : ℕ) (s x : ℝ) :
    (law M m).avg (fun S => gaussAvg f s (x+scaled μ v n m (F S))) =
      ∫ z, windowAvg f μ v M n m (x+z) ∂normal s := by
  unfold windowAvg gaussAvg FiniteLaw.avg
  rw [integral_finset_sum]
  · refine sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]
    exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [add_right_comm x]))
  · exact fun S _ => (h.integrable (by fun_prop)).const_mul _

lemma split_error (hf : Taylor f K) (hM : 0 < M) (μ v : ℝ) (n a b : ℕ) (x : ℝ) :
    |windowAvg f μ v M n (a+b) x -
      (law M a).avg (fun S => windowAvg f μ v M n b (x+scaled μ v n a (F S)))| ≤
      K * (129 / Real.sqrt (v*n)) := by
  have h := split_pair M a b (fun z y => f (x+scaled μ v n a z + scaled μ v n b y))
  unfold windowAvg
  rw [← h]
  refine (FiniteLaw.abs_avg_sub_le _ _ _).trans ?_
  have he : (law M (a+b)).avg (defect M a) ≤ 129 := defect_mean_le (base_regular hM) 0 (a*M) ((a+b)*M)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)) hf.nonneg)
  rw [← FiniteLaw.avg_div, ← FiniteLaw.avg_const_mul]
  apply FiniteLaw.avg_mono
  intro S hs
  refine (hf.lip _ _).trans ?_
  have e : x + scaled μ v n (a+b) (F S) -
      (x + scaled μ v n a (pre M a S) + scaled μ v n b (post M a b S)) =
      defect M a S / Real.sqrt (v*n) := by
    rw [split_eq hs]
    unfold scaled
    push_cast
    ring
  rw [e,abs_of_nonneg (div_nonneg (show 0 ≤ defect M a S from cutDefect_nonneg _ _ _) (Real.sqrt_nonneg _))]


end
end FirstBatch.IV.Grid
