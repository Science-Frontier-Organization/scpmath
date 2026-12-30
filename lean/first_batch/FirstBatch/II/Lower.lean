import FirstBatch.II.Random
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The random access lower bound

For a decoder word z, the ε-noise likelihoods of the words x sum to one.
A tangent line to the exponential at the target Hamming error gives a
lower bound on their expected value for each x. This proves the entropy
bound directly, without introducing conditional entropies or assuming
deterministic encoders.
-/

namespace FirstBatch.II
open Real Finset
noncomputable section

def h₂ (ε : ℝ) := binEntropy ε / log 2
def rate (ε : ℝ) := 1 - h₂ ε
def log₂ (x : ℝ) := log x / log 2

@[simp] theorem rate_zero : rate 0 = 1 := by simp [rate,h₂]

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem rate_pos {ε : ℝ} (h : ε < 1/2) : 0 < rate ε := by
  unfold rate h₂
  apply sub_pos.mpr
  apply (div_lt_one log_two_pos).mpr
  exact binEntropy_lt_log_two.mpr (by rw [← one_div]; exact h.ne)

theorem rate_mul (ε : ℝ) : rate ε * log 2 = log 2 - binEntropy ε := by
  unfold rate h₂
  rw [sub_mul,one_mul,div_mul_cancel₀ _ log_two_pos.ne']

variable {ε : ℝ} {k b : ℕ} {S : Type}

def distBits (z x : Bits k) := ∑ i, err (z i) (x i)
def slope (ε : ℝ) := log (1-ε) - log ε
def baseMass (ε : ℝ) (k : ℕ) := exp (-(k:ℝ) * binEntropy ε)
def likelihood (ε : ℝ) (z x : Bits k) :=
  exp (∑ i, (log (1-ε) - slope ε * err (z i) (x i)))

theorem slope_pos (h : 0 < ε) (e : ε < 1/2) : 0 < slope ε :=
  sub_pos.mpr (log_lt_log h (by linarith))

theorem likelihood_sum (h : 0 < ε) (e : ε < 1/2) (z : Bits k) :
    (∑ x : Bits k, likelihood ε z x) = 1 := by
  let f : Fin k → Bool → ℝ := fun i a => exp (log (1-ε) - slope ε * err (z i) a)
  have hf : ∀ i, (∑ a, f i a) = 1 := by
    intro i
    have h' : 0 < 1-ε := by linarith
    rw [Fintype.sum_bool]
    unfold f slope
    cases z i <;> simp [err,exp_log h,exp_log h']
  simp only [likelihood,exp_sum]
  change (∑ x : Bits k, ∏ i, f i (x i)) = 1
  rw [← Fintype.prod_sum f]
  simp only [hf, Finset.prod_const_one]

theorem likelihood_eq (ε : ℝ) (z x : Bits k) :
    likelihood ε z x = baseMass ε k * exp (slope ε * (k*ε - distBits z x)) := by
  unfold likelihood baseMass distBits
  rw [← exp_add,sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  simp only [slope,binEntropy,log_inv]
  ring

theorem likelihood_line (ε : ℝ) (z x : Bits k) :
    baseMass ε k * (slope ε * (k*ε - distBits z x) + 1) ≤ likelihood ε z x := by
  rw [likelihood_eq]
  exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

variable [Fintype S]

theorem expected_dist (μ : Law S) (a : S → Law (Bits b)) (d : S → Bits b → Bits k)
    (x : Bits k) (h : ∀ i, μ.mean (fun s => (a s).mean
      (fun m => err (d s m i) (x i))) ≤ ε) :
    μ.mean (fun s => (a s).mean (fun m => distBits (d s m) x)) ≤ k*ε := by
  let f := fun i s m => err (d s m i) (x i)
  have e : ∀ s, (a s).mean (fun m => distBits (d s m) x) =
      ∑ i, (a s).mean (f i s) := fun s => (a s).mean_sum (fun i => f i s)
  simp only [e, Law.mean_sum]
  have g := sum_le_sum (s := (univ : Finset (Fin k)))
    (f := fun i => μ.mean (fun s => (a s).mean (f i s))) (g := fun _ => ε) (fun i _ => h i)
  simpa using g

theorem expected_lower (μ : Law S) (a : S → Law (Bits b)) (d : S → Bits b → Bits k)
    (x : Bits k) (he : 0 < ε) (he' : ε < 1/2)
    (h : μ.mean (fun s => (a s).mean (fun m => distBits (d s m) x)) ≤ k*ε) :
    baseMass ε k ≤ μ.mean (fun s => (a s).mean (fun m => likelihood ε (d s m) x)) := by
  have g := μ.mono (fun s => (a s).mono (fun m => likelihood_line ε (d s m) x))
  refine le_trans ?_ g
  simp only [Law.mean_mul,Law.mean_add,Law.mean_sub,Law.mean_const]
  have t := mul_nonneg (slope_pos he he').le (sub_nonneg.mpr h)
  exact le_mul_of_one_le_right (exp_pos _).le (by linarith)

theorem likelihood_budget (he : 0 < ε) (he' : ε < 1/2)
    (a : Bits k → Law (Bits b)) (d : Bits b → Bits k) :
    (∑ x : Bits k, (a x).mean (fun m => likelihood ε (d m) x)) ≤ (2:ℝ)^b := by
  unfold Law.mean
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ m : Bits b, ∑ x : Bits k, likelihood ε (d m) x := by
      exact sum_le_sum fun m _ => sum_le_sum fun x _ =>
        mul_le_of_le_one_left (exp_pos _).le ((a x).prob_le m)
    _ = _ := by simp [likelihood_sum he he',Bits,Fintype.card_fun]

theorem mass_budget (he : 0 < ε) (he' : ε < 1/2)
    (μ : Law S) (a : S → Bits k → Law (Bits b)) (d : S → Bits b → Bits k)
    (h : ∀ x i, μ.mean (fun s => (a s x).mean (fun m => err (d s m i) (x i))) ≤ ε) :
    (2:ℝ)^k * baseMass ε k ≤ (2:ℝ)^b := by
  let f := fun (x : Bits k) (s : S) => (a s x).mean (fun m => likelihood ε (d s m) x)
  calc
    _ = ∑ _x : Bits k, baseMass ε k := by simp [Bits,Fintype.card_fun]
    _ ≤ ∑ x, μ.mean (f x) := sum_le_sum (fun x _ =>
      expected_lower μ (fun s => a s x) d x he he'
        (expected_dist μ _ d x (h x)))
    _ = μ.mean (fun s => ∑ x, f x s) := (μ.mean_sum f).symm
    _ ≤ μ.mean (fun _ => (2:ℝ)^b) :=
      μ.mono (fun s => likelihood_budget he he' (a s) (d s))
    _ = _ := μ.mean_const _

/-- The public and private coin lower bounds, at every length. -/
theorem index_random_lower {coins : Coins} (h0 : 0 ≤ ε) (he : ε < 1/2)
    (h : Random coins ε (indexTask k) b) : rate ε * k ≤ (b : ℝ) := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [rate_zero,one_mul]
    have t : k ≤ b := (index_D k).symm.trans_le (minCost.le h.without_error)
    exact_mod_cast t
  obtain ⟨S,_,μ,a,d,_,g⟩ := h
  have bound := mass_budget h0 he μ a d (fun x i => g x i (x i) rfl)
  unfold baseMass at bound
  have l := Real.log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,log_pow] at l
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [mul_right_comm,rate_mul]
  linarith

theorem Reduces.random_lower {coins : Coins} {X Y : Type} {F : Task X Y}
    (f : Reduces (indexTask k) F) (h0 : 0 ≤ ε) (he : ε < 1/2)
    (h : Random coins ε F b) : rate ε * k ≤ (b : ℝ) :=
  index_random_lower h0 he (f.random h)

end
end FirstBatch.II
