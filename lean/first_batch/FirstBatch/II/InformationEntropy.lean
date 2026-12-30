import FirstBatch.II.Independent
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite entropy in bits and the product bound

This is a separate derivation of the lower bound of §5. Entropy is an
expectation of negative base-two logarithms. A term of weight zero makes
zero contribution. The product comparison is applied to the coordinate
marginals of an arbitrary posterior distribution on the binary cube.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

/-- Shannon entropy in bits. -/
def H (p : Law X) := p.mean (fun x => -log₂ (p.p x))

theorem mean_congr (p : Law X) {f g : X → ℝ} (h : ∀ x, 0 < p.p x → f x = g x) :
    p.mean f = p.mean g := by
  apply sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul,zero_mul]
  · rw [h x hx]

theorem entropy_nonneg (p : Law X) : 0 ≤ H p :=
  p.mean_nonneg fun x => neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (log_nonpos (p.nonneg x) (p.prob_le x)) log_two_pos.le)

/-- Cross entropy comparison, with support required in only one direction. -/
theorem gibbs (p q : Law X) (hq : ∀ x, 0 < p.p x → 0 < q.p x) :
    H p ≤ p.mean (fun x => -log₂ (q.p x)) := by
  have point (x : X) : p.p x * -log₂ (p.p x) ≤
      p.p x * -log₂ (q.p x) + (q.p x - p.p x) / log 2 := by
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · rw [← hx,zero_mul,zero_mul,zero_add,sub_zero]
      exact div_nonneg (q.nonneg x) log_two_pos.le
    have hy := hq x hx
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [log_div hy.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h
    unfold log₂
    rw [← neg_div,← neg_div,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
  calc
    H p ≤ ∑ x, (p.p x * -log₂ (q.p x) + (q.p x - p.p x) / log 2) :=
      sum_le_sum (fun x _ => point x)
    _ = _ := by
      rw [sum_add_distrib,← sum_div,sum_sub_distrib,q.mass,p.mass,sub_self,zero_div,add_zero]
      rfl

/-- Uniform random input, independent of both random tapes. -/
def fair (k : ℕ) : Law (Bits k) where
  p _ := ((2:ℝ)^k)⁻¹
  nonneg _ := by positivity
  mass := by
    simp [Bits,Fintype.card_fun]

theorem fair_pos (z : Bits k) : 0 < (fair k).p z := by
  change 0 < ((2:ℝ)^k)⁻¹
  positivity

theorem fair_log (z : Bits k) : -log₂ ((fair k).p z) = k := by
  change -(log (((2:ℝ)^k)⁻¹) / log 2) = _
  rw [log_inv,log_pow,neg_div,neg_neg,mul_div_cancel_right₀ _ log_two_pos.ne']

@[simp] theorem fair_entropy (k : ℕ) : H (fair k) = k := by
  simp only [H,fair_log,Law.mean_const]

theorem entropy_le_bits (p : Law (Bits k)) : H p ≤ k := by
  simpa only [fair_log,Law.mean_const] using gibbs p (fair k) (fun x _ => fair_pos x)

def coordinate (p : Law (Bits k)) (j : Fin k) := p.map (fun z => z j)

theorem coordinate_pos (p : Law (Bits k)) (z : Bits k) (hz : 0 < p.p z)
    (j : Fin k) : 0 < (coordinate p j).p (z j) := by
  have eq : (coordinate p j).p (z j) =
      ∑ x, (if x j = z j then p.p x else 0) := by
    have he := p.map_mean (fun x => x j) (fun u => if u = z j then 1 else 0)
    simpa [Law.mean,coordinate] using he
  rw [eq]
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun x => if x j = z j then p.p x else 0)
    (fun x _ => by dsimp; split; exact p.nonneg _; exact le_rfl) (mem_univ z))
  simpa using hz

/-- Subadditivity for possibly dependent bits. -/
theorem entropy_subadditive (p : Law (Bits k)) : H p ≤ ∑ j, H (coordinate p j) := by
  let q := Law.table (coordinate p)
  have supp (z : Bits k) (hz : 0 < p.p z) : 0 < q.p z :=
    prod_pos (s := univ) (fun j _ => coordinate_pos p z hz j)
  let f := fun (j : Fin k) (z : Bits k) => -log₂ ((coordinate p j).p (z j))
  calc
    H p ≤ p.mean (fun z => -log₂ (q.p z)) := gibbs p q supp
    _ = p.mean (fun z => ∑ j, f j z) := by
      apply mean_congr
      intro z hz
      simp only [q,Law.table,f,log₂]
      rw [log_prod _ _ (fun j _ => (coordinate_pos p z hz j).ne'),sum_div,sum_neg_distrib]
    _ = ∑ j, p.mean (f j) := p.mean_sum f
    _ = _ := by
      apply sum_congr rfl
      intro j _
      exact (p.map_mean (fun z => z j) (fun v => -log₂ ((coordinate p j).p v))).symm

/-- A fixed Boolean prediction and its error flag determine the original bit. -/
theorem bit_entropy (p : Law Bool) (v : Bool) :
    H p = h₂ (p.mean (fun w => err v w)) := by
  have hm := p.mass
  rw [Fintype.sum_bool] at hm
  cases v
  · simp only [H,h₂,Law.mean,Fintype.sum_bool,err,Bool.false_eq_true,if_false,if_true,
      mul_zero,mul_one,add_zero,binEntropy,log_inv,log₂]
    rw [show 1 - p.p true = p.p false by linarith]
    ring
  · simp only [H,h₂,Law.mean,Fintype.sum_bool,err,Bool.true_eq_false,if_false,if_true,
      mul_zero,mul_one,zero_add,binEntropy,log_inv,log₂]
    rw [show 1 - p.p false = p.p true by linarith]
    ring

theorem entropy_le_one (p : Law Bool) : H p ≤ 1 := by
  rw [bit_entropy p false,h₂]
  exact (div_le_one log_two_pos).mpr binEntropy_le_log_two

theorem mean_h₂_le (p : Law X) (f : X → ℝ) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    p.mean (fun x => h₂ (f x)) ≤ h₂ (p.mean f) := by
  have hh := strictConcave_binEntropy.concaveOn.le_map_sum (t := univ) (w := p.p) (p := f)
    (fun x _ => p.nonneg x) p.mass (fun x _ => h x)
  simp only [smul_eq_mul] at hh
  simp only [h₂,Law.mean,← mul_div_assoc,← sum_div]
  exact div_le_div_of_nonneg_right hh log_two_pos.le

theorem h₂_mono {x ε : ℝ} (hx : 0 ≤ x) (he : x ≤ ε) (hh : ε < 1/2) :
    h₂ x ≤ h₂ ε := by
  have h : ε ≤ (2:ℝ)⁻¹ := by rw [← one_div]; exact hh.le
  exact div_le_div_of_nonneg_right (binEntropy_strictMonoOn.monotoneOn
    ⟨hx,he.trans h⟩ ⟨hx.trans he,h⟩ he) log_two_pos.le

end
end FirstBatch.II.Information
