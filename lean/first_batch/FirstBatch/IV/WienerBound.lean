import FirstBatch.IV.WienerRefine
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Uniform bounds on dyadic increments

A fourth-moment bound and the first Borel–Cantelli lemma suffice. No
independence across successive refinement levels is used. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory Finset Real Filter Grid
open scoped ENNReal
noncomputable section

def decay : ℝ := 9 / 10
def ratio : ℝ := 2 * ((1/2)^2 / decay^4)
def fourth : ℝ := ∫ x, |x|^4 ∂normal 1

lemma decay_pos : 0 < decay := by norm_num [decay]
lemma decay_lt : decay < 1 := by norm_num [decay]
lemma ratio_pos : 0 < ratio := by norm_num [ratio,decay]
lemma ratio_lt : ratio < 1 := by norm_num [ratio,decay]

lemma fourth_normal (n : ℕ) :
    (∫ x, |x|^4 ∂normal (mesh n)) = mesh n ^ 2 * fourth := by
  rw [normal_integral (mesh_pos n).le (fun x => |x|^4) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_pow,integral_const_mul,fourth,
    show √(mesh n)^4 = mesh n ^ 2 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (mesh_pos _).le]]

def badCell (n k : ℕ) : Set Sample :=
  {ω | decay^n ≤ |noise ω (increment n k)|}

def badLevel (n : ℕ) : Set Sample := ⋃ k ∈ range (2^n), badCell n k

lemma badCell_bound (n k : ℕ) :
    law.real (badCell n k) ≤ mesh n ^ 2 * fourth / (decay^n)^4 := by
  let X := fun ω => noise ω (increment n k)
  have hm : Measurable X := measurable_noise _
  have he : law.map X = normal (mesh n) := increment_distribution n k
  have mf : Measurable (fun x : ℝ => |x|^4) := by fun_prop
  have hi : Integrable (fun ω => |X ω|^4) law := by
    apply (integrable_map_measure mf.aestronglyMeasurable hm.aemeasurable).mp
    rw [he]
    exact normal_integrable_abs_pow _ _
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by
    exact pow_nonneg (abs_nonneg _) _) hi ((decay^n)^4)
  have ht : (∫ ω, |X ω|^4 ∂law) = mesh n^2 * fourth := by
    rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable,he,fourth_normal]
  rw [ht] at h
  have hp := decay_pos
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hω =>
    pow_le_pow_left₀ (pow_nonneg hp.le n) hω 4)) (by positivity)) h

lemma badLevel_bound (n : ℕ) :
    law.real (badLevel n) ≤ ratio^n * fourth := by
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k _ => badCell_bound n k).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ratio,mesh,mul_pow,div_pow ((1/2:ℝ)^2) (decay^4) n,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  rw [Nat.mul_comm 2 n,Nat.mul_comm 4 n]
  ring

def Good (ω : Sample) : Prop :=
  ∀ᶠ n in atTop, ∀ k < 2^n, |noise ω (increment n k)| ≤ decay^n

lemma good_ae : ∀ᵐ ω ∂law, Good ω := by
  have hs : Summable (fun n => law.real (badLevel n)) :=
    Summable.of_nonneg_of_le (fun n => measureReal_nonneg) badLevel_bound
      ((summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_right fourth)
  have hsum : (∑' n, law (badLevel n)) ≠ ∞ := by
    have he (n) : ENNReal.ofReal (law.real (badLevel n)) = law (badLevel n) :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    simp_rw [← he,← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro k hk
  exact le_of_not_ge fun h => hn (Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr hk,h⟩)

end
end FirstBatch.IV.Wiener
