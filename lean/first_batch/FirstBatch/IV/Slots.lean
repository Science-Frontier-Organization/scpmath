import FirstBatch.IV.SlotCost
import FirstBatch.IV.Clock
import FirstBatch.IV.Adder
import FirstBatch.IV.Glue

/-! # Independent slot couplings and their total cost -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

abbrev Index (b : ℕ) := ℕ × Fin b
abbrev State (b : ℕ) := Index b → Draw

variable {b n k : ℕ} {R : ℝ}

def targets (R : ℝ) (s : Index b) := admissible b (s.1+1) R

lemma targets_subset (R : ℝ) (s : Index b) : targets R s ⊆ range (s.1+1) :=
  filter_subset _ _

def localLaw (R : ℝ) (s : Index b) := draw (Nat.succ_pos s.1) (targets_subset R s)

abbrev Coupled (b n : ℕ) (R : ℝ) (P : FiniteLaw (State b)) :=
  FiniteLaw.Independent (localLaw R) (slots b n) P

lemma exists_coupled (b n : ℕ) (R : ℝ) : ∃ P, Coupled b n R P :=
  FiniteLaw.independent_exists (∅,0) (localLaw R) (slots b n)

def valid (n : ℕ) (R : ℝ) (x : State b) :=
  ∀ s ∈ slots b n, x s ∈ (localLaw R s).atoms

lemma valid.pick_lt {x : State b} (h : valid n R x) {s : Index b} (hs : s ∈ slots b n) :
    pick (x s) < s.1 + 1 := mem_range.mp (pick_mem (hi := Nat.succ_pos _)
      (hA := targets_subset R s) (h s hs))

lemma valid.boxes {x : State b} (h : valid n R x) {s : Index b} (hs : s ∈ slots b n) :
    (x s).1 ⊆ targets R s := (bits_atoms _).mp ((FiniteLaw.mem_pair _ _).mp (h s hs)).1

def target (x : State b) (s : Index b) : Fin (s.1+1) :=
  if h : pick (x s) < s.1+1 then ⟨pick (x s),h⟩ else 0

lemma valid.target_eq {x : State b} (h : valid n R x) {s : Index b} (hs : s ∈ slots b n) :
    (target x s).val = pick (x s) := by rw [target,dif_pos (h.pick_lt hs)]

def path (x : State b) : History b := fun i j => target x (i,j)

lemma slot_uniform (R : ℝ) (s : Index b) (j : Fin (s.1+1)) :
    (localLaw R s).avg (fun z => if pick z = j.val then 1 else 0) = 1/(s.1+1:ℝ) := by
  simpa [localLaw] using pick_uniform (Nat.succ_pos _) (targets_subset R s) (mem_range.mpr j.isLt)

lemma slot_short (R : ℝ) (s : Index b) (B : Finset ℕ) (hB : B ⊆ range (s.1+1)) :
    (localLaw R s).avg (fun z => if pick z ∈ B then 1 else 0) = rate (s.1+1) B :=
  pick_short (Nat.succ_pos _) (targets_subset R s) B hB

def error (n : ℕ) (R : ℝ) (x : State b) :=
  ∑ s ∈ slots b n, cost (targets R s) (x s)

lemma error_nonneg (n : ℕ) (R : ℝ) (x : State b) : 0 ≤ error n R x :=
  sum_nonneg fun _ _ => cost_nonneg _ _

lemma sum_rates (b n : ℕ) (R : ℝ) :
    ∑ s ∈ slots b n, rate (s.1+1) (targets R s) ^ 2 =
      (b:ℝ) * ∑ i ∈ Icc 1 n, (shortRate b i R)^2 := by
  have he : (range n).image Nat.succ = Icc 1 n := by
    ext i
    simp only [mem_image,mem_range,mem_Icc]
    refine ⟨?_,fun h => ⟨i-1,by omega,by omega⟩⟩
    rintro ⟨j,hj,rfl⟩
    omega
  rw [slots,sum_product,← he,sum_image Nat.succ_injective.injOn,mul_sum]
  simp [sum_const,nsmul_eq_mul,shortRate,rate,targets]

lemma sum_rates_le (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) :
    ∑ s ∈ slots b n, rate (s.1+1) (targets R s) ^ 2 ≤ R^2*(1+Real.log (n+1)) := by
  rw [sum_rates]
  refine (mul_le_mul_of_nonneg_left (shortRate_total_le hb n hR) (by positivity)).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]

def errorBound (k n : ℕ) (R : ℝ) :=
  FiniteLaw.sumFactor k * (1 + costMax k * (R^2*(1+Real.log (n+1))))^k

/-- Occupied-box analogue of Lemma 5.3, summed over all slots. -/
theorem error_moment {P : FiniteLaw (State b)} (h : Coupled b n R P) (hb : 0 < b)
    (hR : 0 ≤ R) (k : ℕ) :
    P.avg (fun x => (error n R x)^k) ≤ errorBound k n R := by
  let w (s : Index b) := costMax k * (rate (s.1+1) (targets R s))^2
  have hn (s : Index b) (_ : s ∈ slots b n) : 0 ≤ w s :=
    mul_nonneg (costMax_nonneg _) (sq_nonneg _)
  have he := h.sum_moment (fun s z => cost (targets R s) z) w
    (fun _ _ _ _ => cost_nonneg _ _) hn k (fun s _ _ hj hk =>
      cost_moment_le (Nat.succ_pos _) (targets_subset R s) hj hk)
  refine he.trans ?_
  apply mul_le_mul_of_nonneg_left _ (FiniteLaw.sumFactor_nonneg _)
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg hn))
  refine add_le_add le_rfl ?_
  unfold w
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_rates_le hb n hR) (costMax_nonneg _)

end
end FirstBatch.IV.Slot
