import FirstBatch.II.Lower
import Mathlib.Data.Nat.Choose.Sum

/-!
# Random access upper bound, part III

A modal binomial term has probability at least 1/(k+1). Moving one
step to its left creates a uniform error margin of at least 1/(2k)
and costs at most a further polynomial factor in the sphere size.
-/

namespace FirstBatch.II
open Finset Real
noncomputable section

variable {ε : ℝ} {k s t : ℕ}

def atom (ε : ℝ) (k i : ℕ) : ℝ := k.choose i * ε^i * (1-ε)^(k-i)

theorem atom_mass (ε : ℝ) (k : ℕ) : ∑ i ∈ range (k+1), atom ε k i = 1 := by
  simpa [atom,mul_left_comm,mul_comm,mul_assoc] using (add_pow ε (1-ε) k).symm

theorem atom_step (ε : ℝ) (h : s < k) :
    atom ε k (s+1) * (((s:ℝ)+1)*(1-ε)) = atom ε k s * (((k:ℝ)-s)*ε) := by
  have hg : (k.choose (s+1) : ℝ) * (s+1 : ℝ) = (k.choose s : ℝ) * ((k:ℝ)-s) := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast Nat.choose_succ_right_eq k s
  unfold atom
  rw [show k-s = k-(s+1)+1 by omega,pow_succ (1-ε),pow_succ ε]
  linear_combination (ε^s*(1-ε)^(k-(s+1))*ε*(1-ε)) * hg

theorem modal (ε : ℝ) (k : ℕ) :
    ∃ s, s ≤ k ∧ 1 ≤ ((k:ℝ)+1)*atom ε k s ∧ ∀ i ≤ k, atom ε k i ≤ atom ε k s := by
  obtain ⟨s,hs,h⟩ := (range (k+1)).exists_max_image (atom ε k)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero k))
  have g : ∀ i ≤ k, atom ε k i ≤ atom ε k s := fun i hi => h i (mem_range.mpr (by omega))
  refine ⟨s,Nat.le_of_lt_succ (mem_range.mp hs),?_,g⟩
  have e := sum_le_sum (s := range (k+1)) (f := atom ε k) (g := fun _ => atom ε k s)
    (fun i hi => h i hi)
  rw [atom_mass] at e
  simpa using e

theorem modal_bounds (he : 0 < ε) (he' : ε < 1/2) (hs : s ≤ k)
    (large : 1 ≤ ((k:ℝ)+1)*atom ε k s) (peak : ∀ i ≤ k, atom ε k i ≤ atom ε k s) :
    (k:ℝ)*ε - 1 ≤ s ∧ (s:ℝ) ≤ ((k:ℝ)+1)*ε := by
  have pos : 0 < atom ε k s := by
    by_contra h
    have e := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (k:ℝ)+1) (not_lt.mp h)
    linarith
  constructor
  · rcases hs.eq_or_lt with rfl | g
    · nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have a := mul_le_mul_of_nonneg_right (peak (s+1) g)
      (show 0 ≤ ((s:ℝ)+1)*(1-ε) from mul_nonneg (by positivity) (by linarith))
    rw [atom_step ε g] at a
    have := le_of_mul_le_mul_left a pos
    linarith
  · cases s with
    | zero => simp; positivity
    | succ s =>
      have g : s < k := by omega
      have d : (s:ℝ) < k := by exact_mod_cast g
      have a := mul_le_mul_of_nonneg_right (peak s g.le)
        (mul_nonneg (sub_nonneg.mpr d.le) he.le)
      rw [← atom_step ε g] at a
      have := le_of_mul_le_mul_left a pos
      push_cast
      linarith

theorem atom_likelihood (he : 0 < ε) (he' : ε < 1/2) (hs : s ≤ k) :
    atom ε k s = (k.choose s : ℝ) * baseMass ε k * exp (slope ε * ((k:ℝ)*ε-s)) := by
  have e : 0 < 1-ε := by linarith
  have h1 : ε^s = exp ((s:ℝ)*log ε) := by rw [exp_nat_mul,exp_log he]
  have h2 : (1-ε)^(k-s) = exp (((k:ℝ)-s)*log (1-ε)) := by
    rw [← Nat.cast_sub hs,exp_nat_mul,exp_log e]
  unfold atom baseMass
  rw [h1,h2,mul_assoc,← exp_add,mul_assoc,← exp_add]
  congr 2
  simp only [slope,binEntropy,log_inv]
  ring

theorem prev_choose (k t : ℕ) :
    (k.choose (t+1) : ℝ) ≤ (k.choose t : ℝ) * ((k:ℝ)+1) := by
  have h : k.choose (t+1) ≤ k.choose t * (k+1) := by
    have e := Nat.mul_le_mul_left (k.choose (t+1)) (show 1 ≤ t+1 by omega)
    rw [Nat.mul_one,Nat.choose_succ_right_eq] at e
    exact e.trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast h

/-- The sphere volume bound in the multiplicative form needed by the code. -/
theorem radius_exists (he : 0 < ε) (he' : ε < 1/2) (big : 1 < (k:ℝ)*ε) :
    ∃ t : ℕ, (t:ℝ)+1/2 ≤ k*ε ∧
      1 ≤ (k.choose t : ℝ) * ((k:ℝ)+1)^2 * baseMass ε k * exp (slope ε) := by
  obtain ⟨s,hs,large,peak⟩ := modal ε k
  obtain ⟨low,high⟩ := modal_bounds he he' hs large peak
  cases s with
  | zero => simp at low; linarith
  | succ t =>
    push_cast at high
    refine ⟨t,by linarith,?_⟩
    have hsl := slope_pos he he'
    have hx : exp (slope ε * ((k:ℝ)*ε-(↑(t+1 : ℕ) : ℝ))) ≤ exp (slope ε) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hsl.le (by linarith))
    rw [atom_likelihood he he' hs] at large
    refine large.trans ?_
    have g := mul_le_mul_of_nonneg_right (prev_choose k t) (exp_pos (-(k:ℝ)*binEntropy ε)).le
    have d := mul_le_mul g hx (exp_pos _).le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (exp_pos _).le)
    calc
      _ ≤ ((k:ℝ)+1) * ((k.choose t * ((k:ℝ)+1)) * baseMass ε k * exp (slope ε)) :=
        mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by ring

end
end FirstBatch.II
