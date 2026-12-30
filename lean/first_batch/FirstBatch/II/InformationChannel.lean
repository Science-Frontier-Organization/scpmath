import FirstBatch.II.InformationEntropy

/-!
# Posterior and entropy identities at a fixed public seed

The message channel may be stochastic. It has no query argument.
The posterior for a message with zero probability is assigned the uniform
law, and every conditional quantity weights it by zero.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

variable {Y : Type} [Fintype Y]

def atom (p : ℝ) := p * -log₂ p

theorem atom_mul (x y : ℝ) : atom (x*y) = atom x * y + x * atom y := by
  by_cases hx : x = 0
  · simp [atom,hx]
  by_cases hy : y = 0
  · simp [atom,hy]
  unfold atom log₂
  rw [log_mul hx hy]
  ring

theorem entropy_expand (p : Law X) (a : X → Law Y) :
    ∑ x, ∑ y, atom (p.p x * (a x).p y) = H p + p.mean (fun x => H (a x)) := by
  unfold H Law.mean
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [atom_mul,sum_add_distrib,← mul_sum,(a x).mass,mul_one]
  rfl

/-- A channel from a k-bit word to a b-bit message. -/
abbrev Channel (k b : ℕ) := Bits k → Law (Bits b)

variable (a : Channel k b)

def sent : Law (Bits b) where
  p m := (fair k).mean (fun z => (a z).p m)
  nonneg m := (fair k).mean_nonneg (fun z => (a z).nonneg m)
  mass := by
    rw [← (fair k).mean_sum (fun m z => (a z).p m)]
    simp [Law.mass]

def posterior (m : Bits b) : Law (Bits k) :=
  if hp : (sent a).p m = 0 then fair k else
  { p := fun z => (fair k).p z * (a z).p m / (sent a).p m
    nonneg := fun z => div_nonneg (mul_nonneg ((fair k).nonneg z) ((a z).nonneg m)) ((sent a).nonneg m)
    mass := by
      rw [← sum_div]
      exact div_self hp }

theorem posterior_apply (m : Bits b) (z : Bits k) :
    (posterior a m).p z =
      if (sent a).p m = 0 then (fair k).p z else
        (fair k).p z * (a z).p m / (sent a).p m := by
  by_cases hp : (sent a).p m = 0 <;> simp [posterior,hp]

/-- Both ways of computing the mass of (Z=z,M=m) agree. -/
theorem bayes (m : Bits b) (z : Bits k) :
    (sent a).p m * (posterior a m).p z = (fair k).p z * (a z).p m := by
  rw [posterior_apply]
  split
  next hp =>
    have hz : (a z).p m = 0 := (fair k).zero_support
      (f := fun w => (a w).p m) (fun w => (a w).nonneg m) hp.le (fair_pos z)
    rw [hp,hz,zero_mul,mul_zero]
  next hp => exact mul_div_cancel₀ _ hp

theorem bayes_mean (f : Bits k → Bits b → ℝ) :
    (sent a).mean (fun m => (posterior a m).mean (fun z => f z m)) =
      (fair k).mean (fun z => (a z).mean (f z)) := by
  simp only [Law.mean,mul_sum,← mul_assoc,bayes]
  rw [sum_comm]

/-- H(Z | M) at the fixed seed. -/
def after := (sent a).mean (fun m => H (posterior a m))

/-- H(Zⱼ | M) at the fixed seed. -/
def afterBit (j : Fin k) := (sent a).mean (fun m => H (coordinate (posterior a m) j))

/-- H(M | Z), including all private encoder randomness. -/
def encoding := (fair k).mean (fun z => H (a z))

/-- Expand joint entropy in both possible orders. -/
theorem chain_rule :
    H (fair k) + encoding a = H (sent a) + after a := by
  unfold encoding after
  rw [← entropy_expand,← entropy_expand,sum_comm]
  simp only [bayes]

theorem after_bounds : 0 ≤ after a ∧ after a ≤ k :=
  ⟨(sent a).mean_nonneg (fun _ => entropy_nonneg _),
    ((sent a).mono (fun m => entropy_le_bits (posterior a m))).trans_eq
      ((sent a).mean_const _ )⟩

theorem afterBit_bounds (j : Fin k) : 0 ≤ afterBit a j ∧ afterBit a j ≤ 1 :=
  ⟨(sent a).mean_nonneg (fun _ => entropy_nonneg _),
    ((sent a).mono (fun m => entropy_le_one (coordinate (posterior a m) j))).trans_eq
      ((sent a).mean_const _)⟩

theorem encoding_bounds : 0 ≤ encoding a ∧ encoding a ≤ b :=
  ⟨(fair k).mean_nonneg (fun _ => entropy_nonneg _),
    ((fair k).mono (fun z => entropy_le_bits (a z))).trans_eq ((fair k).mean_const _)⟩

theorem after_subadditive : after a ≤ ∑ j, afterBit a j := by
  exact ((sent a).mono (fun m => entropy_subadditive (posterior a m))).trans_eq
    ((sent a).mean_sum (fun j m => H (coordinate (posterior a m) j)))

theorem fixed_message_bound : H (fair k) - after a ≤ b := by
  linarith only [chain_rule a,(encoding_bounds a).1,entropy_le_bits (sent a)]

end
end FirstBatch.II.Information
