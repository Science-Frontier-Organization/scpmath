import FirstBatch.IV.CLTPoissonSpace
import FirstBatch.IV.WienerGrid
import FirstBatch.IV.WienerBound

/-! # IV §4.3. Uniform approximation on sets with controlled dyadic increments -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

namespace Tight
open Wiener

def time (n k : ℕ) (hk : k ≤ 2^n) : ↥Grid.interval :=
  ⟨k * mesh n,mul_nonneg (by positivity) (mesh_pos n).le,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ 2^n)
      (mesh_pos n).le).trans_eq (mesh_cancel n)⟩

lemma cell_le (n : ℕ) (t : ↥Grid.interval) : cell n ↑t ≤ 2^n :=
  (Wiener.cell_mono n t.property.2).trans_eq (cell_one n)

def floorTime (n : ℕ) (t : ↥Grid.interval) := time n (cell n t) (cell_le n t)

def tube (M : ℝ) : Set PathSpace :=
  {f | f ⟨0,le_rfl,zero_le_one⟩ = 0 ∧ ∀ n k (hk : k < 2^n),
      |f (time n (k+1) hk) - f (time n k hk.le)| ≤ M*decay^n}

lemma floorTime_limit (t : ↥Grid.interval) :
    Tendsto (fun n => floorTime n t) atTop (𝓝 t) :=
  tendsto_subtype_rng.mpr (down_tendsto t.property.1)

lemma refine_time {n k : ℕ} (hk : k ≤ 2^n) (hl : 2*k ≤ 2^(n+1)) :
    time (n+1) (2*k) hl = time n k hk := by
  apply Subtype.ext
  simp only [time,mesh,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {M : ℝ} {f : PathSpace}

lemma step (hM : 0 ≤ M) (hf : f ∈ tube M) (n : ℕ) (t : ↥Grid.interval) :
    dist (f (floorTime n t)) (f (floorTime (n+1) t)) ≤ M * decay^n := by
  have hu := cell_le (n+1) t
  rcases cell_succ n t.property.1 with he|he
  · rw [he] at hu
    have et : floorTime (n+1) t = time (n+1) (2*cell n t) hu := by
      apply Subtype.ext
      simp only [floorTime,time,he]
    rw [et,refine_time (cell_le n t)]
    unfold floorTime
    rw [dist_self]
    exact mul_nonneg hM (pow_nonneg decay_pos.le _)
  · rw [he] at hu
    have et : floorTime (n+1) t = time (n+1) (2*cell n t+1) hu := by
      apply Subtype.ext
      simp only [floorTime,time,he]
    have hz : 2*cell n ↑t < 2^(n+1) := hu
    have h := hf.2 (n+1) _ hz
    rw [refine_time (cell_le n t)] at h
    rw [et,dist_comm,Real.dist_eq]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one decay_pos.le decay_lt.le (Nat.le_succ _)) hM)

lemma tail_bound (hM : 0 ≤ M) (hf : f ∈ tube M) (n : ℕ) (t : ↥Grid.interval) :
    dist (f (floorTime n t)) (f t) ≤ 10*M*decay^n := by
  have hh : Tendsto (fun j => f (floorTime j t)) atTop (𝓝 (f t)) :=
    f.continuous.continuousAt.tendsto.comp (floorTime_limit t)
  have hb := dist_le_of_le_geometric_of_tendsto₀ decay (M*decay^n)
    (f := fun j => f (floorTime (j+n) t)) decay_lt (fun j => by
      dsimp only
      rw [show j+1+n = j+n+1 by omega,mul_assoc,← pow_add,Nat.add_comm n j]
      exact step hM hf _ _)
    ((tendsto_add_atTop_iff_nat n).mpr hh)
  simp only [zero_add] at hb
  exact hb.trans_eq (by unfold decay; ring)

lemma bound (hM : 0 ≤ M) (hf : f ∈ tube M) (t : ↥Grid.interval) :
    |f t| ≤ 11*M := by
  have hz : time 0 0 (by norm_num) = ⟨0,le_rfl,zero_le_one⟩ := by
    apply Subtype.ext
    simp [time]
  have hu : |f (floorTime 0 t)| ≤ M := by
    have hl := cell_le 0 t
    rw [pow_zero] at hl
    rcases (show cell 0 ↑t = 0 ∨ cell 0 ↑t = 1 by omega) with e|e
    · have he : floorTime 0 t = time 0 0 (by norm_num) := by
        apply Subtype.ext
        simp only [floorTime,time,e]
      rw [he,hz,hf.1,abs_zero]
      exact hM
    · have he : floorTime 0 t = time 0 (0+1) (by norm_num) := by
        apply Subtype.ext
        simp only [floorTime,time,e]
      rw [he]
      simpa only [hz,hf.1,sub_zero,pow_zero,mul_one] using hf.2 0 0 (by norm_num)
  have ht := tail_bound hM hf 0 t
  rw [dist_comm,Real.dist_eq,pow_zero,mul_one] at ht
  linarith only [abs_sub_abs_le_abs_sub (f t) (f (floorTime 0 t)),ht,hu]

end Tight

end
end FirstBatch.IV.Poisson
