import FirstBatch.V.Protocol
import Mathlib.MeasureTheory.Function.Floor

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- Offer at most the remaining budget. Nothing is silently charged for
finishing a hypothetical round after the money has run out. -/
def offerFor (H : ℕ) (m : ℝ) (w : Path) (i : ℕ) :=
  min (patience H (w i).2) ⌊m - spent (cost H) i w⌋₊

def paidFor (H : ℕ) (m : ℝ) (w : Path) (i : ℕ) :=
  (billed (time w i) (offerFor H m w i) : ℝ)

variable {H : ℕ} {m : ℝ} {w v : Path} {n i : ℕ}

theorem meas_offerFor (H : ℕ) (m : ℝ) (i : ℕ) :
    Measurable fun w => offerFor H m w i :=
  ((meas_patience H).comp (measurable_pi_apply i).snd).min
    (measurable_const.sub (meas_spent (meas_cost H) i)).nat_floor

theorem offer_cap (D : Cap) (m : ℝ) (w : Path) (i : ℕ) :
    inCap D (offerFor (horizon D m) m w i) := by
  have e : offerFor (horizon D m) m w i ≤ horizon D m :=
    (min_le_left _ _).trans (patience_le _ _)
  cases D with
  | none => exact le_rfl
  | some d => exact e.trans (min_le_left _ _)

theorem offer_out (h : m ≤ spent (cost H) i w) : offerFor H m w i = 0 := by
  rw [offerFor,Nat.floor_of_nonpos (sub_nonpos.mpr h),min_eq_right (Nat.zero_le _)]

theorem offer_finite (h : 0 < H) (m : ℝ) (w : Path) (i : ℕ) (hi : ⌊m⌋₊+1 ≤ i) :
    offerFor H m w i = 0 := by
  apply offer_out
  have t : (⌊m⌋₊:ℝ)+1 ≤ i := by exact_mod_cast hi
  exact (Nat.lt_floor_add_one m).le.trans (t.trans ((cost_bounds h).bounds w i).1)

theorem paid_small (H : ℕ) (m : ℝ) (w : Path) (i : ℕ) :
    paidFor H m w i ≤ cost H (w i) := by
  rw [paidFor,cost,←billed_combine _ (show offerFor H m w i ≤ patience H (w i).2 from min_le_left _ _)]
  exact Nat.cast_le.mpr (min_le_left _ _)

theorem paid_prefix (H : ℕ) (hm : 0 ≤ m) (w : Path) (n : ℕ) :
    ∑ i ∈ range n, paidFor H m w i ≤ m := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : spent (cost H) n w ≤ m
    · have a : (∑ i ∈ range n, paidFor H m w i) ≤ spent (cost H) n w :=
        sum_le_sum (fun i _ => paid_small H m w i)
      have b : paidFor H m w n ≤ m-spent (cost H) n w :=
        (Nat.cast_le.mpr ((billed_le _ _).trans (min_le_right _ _))).trans
          (Nat.floor_le (sub_nonneg.mpr h))
      linarith
    · rw [paidFor,offer_out (le_of_not_ge h),billed_zero,Nat.cast_zero,add_zero]
      exact ih

theorem paid_total (H : ℕ) (hm : 0 ≤ m) (w : Path) (s : Finset ℕ) :
    ∑ i ∈ s, paidFor H m w i ≤ m := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  apply le_trans _ (paid_prefix H hm w n)
  exact sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => Nat.cast_nonneg _

theorem challenge (h : 0 < H) (e : seeds w v)
    (g : spent (cost H) n w ≤ m)
    (q : ∀ j < n, matchAt w v j (offerFor H m w j)) (hi : i < n) :
    cost H (v i) = cost H (w i) ∧ obs H (v i) = obs H (w i) ∧ proxy H (v i) = proxy H (w i) := by
  have b : spent (cost H) (i+1) w ≤ m := ((cost_bounds h).mono w (show i+1 ≤ n from hi)).trans g
  rw [spent_succ] at b
  have k : billed (time w i) (patience H (w i).2) ≤ offerFor H m w i :=
    le_min (billed_le _ _) (Nat.le_floor (le_sub_iff_add_le'.mpr b))
  have a := record_extended (record_le _ _ k (q i hi))
  have z := (observable H (v i)).symm
  rw [e i,a,observable] at z
  exact ⟨congrArg Prod.fst z,congrArg (fun x => x.2.1) z,congrArg (fun x => x.2.2) z⟩

theorem spent_known (h : 0 < H) (e : seeds w v)
    (g : spent (cost H) n w ≤ m)
    (q : ∀ j < n, matchAt w v j (offerFor H m w j)) :
    spent (cost H) n v = spent (cost H) n w :=
  sum_congr rfl fun _ hi => (challenge h e g q (mem_range.mp hi)).1

end
end FirstBatch.V
