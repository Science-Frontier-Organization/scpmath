import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

namespace FirstBatch.IV.Checks.Sample
open Real
noncomputable section

/-! Appendix B.1, validating the printed fixed-sample statistics. The integers
are observations. The logarithms are enclosed using exact integer certificates. -/

def P (x : ℝ) : ℝ := x - x^2/2 + x^3/3 - x^4/4 + x^5/5 - x^6/6

lemma estimate {x : ℝ} (h : 0 ≤ x) (s : x ≤ 6/1000) :
    |128 * log (1+x) - 128 * P x| ≤ 1 / 10^13 := by
  have e := abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg, abs_of_nonneg h]; linarith) 6
  rw [abs_neg, abs_of_nonneg h, sub_neg_eq_add] at e
  have b : x ^ (6+1) / (1 - x) ≤ (1:ℝ) / (128 * 10^13) := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    have f := pow_le_pow_left₀ h s (6+1)
    linarith
  have a := abs_le.mp (e.trans b)
  simp_rw [Finset.sum_range_succ] at a
  norm_num at a
  unfold P
  rw [abs_le]
  constructor <;> linarith

def S : ℕ := 10^15

def rootBox (n b a : ℕ) : Bool :=
  decide (0 < n ∧ 0 < b ∧ a+1 ≤ 6*10^12 ∧
          b*(S+a)^128 ≤ n*S^128 ∧ n*S^128 ≤ b*(S+(a+1))^128)

lemma enclosed {n b a : ℕ} (h : rootBox n b a = true) :
    128 * P ((a:ℝ)/S) - 1/10^13 ≤ log n - log b ∧
    log n - log b ≤ 128 * P (((a:ℝ)+1)/S) + 1/10^13 := by
  simp only [rootBox,decide_eq_true_eq] at h
  obtain ⟨hn,hb,hz,hl,hu⟩ := h
  have hp : 0 < (S:ℝ) := by norm_num [S]
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have z : (a:ℝ)+1 ≤ 6*10^12 := by exact_mod_cast hz
  have z' : ((a:ℝ)+1)/S ≤ 6/1000 := by
    rw [div_le_iff₀ hp]
    norm_num [S]
    linarith only [z]
  have f (x : ℝ) (hx : 0 ≤ x) :
      log ((b:ℝ) * (S+x)^128) = log b + 128*log S + 128*log (1+x/S) := by
    have e : (S:ℝ)+x = S*(1+x/S) := by field_simp
    have ha := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hp.le)
    rw [e,log_mul pb.ne' (pow_ne_zero 128 (mul_ne_zero hp.ne' ha.ne')),log_pow,log_mul hp.ne' ha.ne']
    norm_num
    ring
  have g : log (↑n * (S:ℝ)^128) = log n + 128*log S := by
    rw [log_mul pn.ne' (pow_ne_zero 128 hp.ne'),log_pow]
    norm_num
  have l : (b:ℝ)*((S:ℝ)+ (a:ℝ))^128 ≤ (n:ℝ)*(S:ℝ)^128 := by exact_mod_cast hl
  have u : (n:ℝ)*(S:ℝ)^128 ≤ (b:ℝ)*((S:ℝ)+ ((a:ℝ)+1))^128 := by exact_mod_cast hu
  have pa : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  have qa := add_nonneg pa zero_le_one
  have e := log_le_log (mul_pos pb (pow_pos (add_pos_of_pos_of_nonneg hp pa) _)) l
  have d := log_le_log (mul_pos pn (pow_pos hp _)) u
  rw [f _ pa, g] at e
  rw [g, f _ qa] at d
  have l' := abs_le.mp (estimate (x := (a:ℝ)/S) (div_nonneg pa hp.le)
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans z'))
  have u' := abs_le.mp (estimate (x := ((a:ℝ)+1)/S) (div_nonneg qa hp.le) z')
  constructor <;> linarith only [e,d,l',u']

lemma two :
    128 * P (5429901112802/S) - 1/10^13 ≤ log 2 ∧
    log 2 ≤ 128 * P (5429901112803/S) + 1/10^13 := by
  have h := enclosed (n:=2) (b:=1) (a:=5429901112802) (by decide +kernel)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,log_one,sub_zero] at h
  norm_num at h ⊢
  exact h

end
end FirstBatch.IV.Checks.Sample
