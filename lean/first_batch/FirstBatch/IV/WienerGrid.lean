import FirstBatch.IV.WienerRefine

/-! # Truncation to dyadic times

At each resolution the process is constant on half-open mesh intervals.
These approximations use exactly the innovations of the completed cells. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory Finset Real Filter Topology Grid
noncomputable section

def cell (n : ℕ) (t : ℝ) := ⌊(2:ℝ)^n * t⌋₊

def down (n : ℕ) (t : ℝ) := (cell n t : ℝ) * mesh n

def point (n : ℕ) (t : ℝ) : Vec := prefixVec n (cell n t)

def stage (n : ℕ) (ω : Sample) (t : ℝ) := noise ω (point n t)

lemma cell_zero (n : ℕ) : cell n 0 = 0 := by simp [cell]

lemma cell_one (n : ℕ) : cell n 1 = 2^n := by
  rw [cell,mul_one,← Nat.cast_ofNat (n := 2),← Nat.cast_pow,Nat.floor_natCast]

lemma cell_mono (n : ℕ) : Monotone (cell n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

lemma cell_succ (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cell (n+1) t = 2 * cell n t ∨ cell (n+1) t = 2 * cell n t + 1 := by
  have hl : 2 * cell n t ≤ cell (n+1) t := by
    unfold cell
    apply Nat.le_floor
    push_cast
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hu : cell (n+1) t < 2 * cell n t + 2 := by
    unfold cell
    rw [Nat.floor_lt (by positivity),pow_succ',mul_assoc]
    push_cast
    linarith only [Nat.lt_floor_add_one ((2:ℝ)^n * t)]
  omega

lemma mesh_cancel (n : ℕ) : (2:ℝ)^n * mesh n = 1 := by
  rw [mesh,← mul_pow]
  norm_num

lemma mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)

lemma down_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    down n t ≤ t ∧ t < down n t + mesh n := by
  have hp := mesh_pos n
  have hz : (2:ℝ)^n * t * mesh n = t := by rw [mul_right_comm,mesh_cancel,one_mul]
  unfold down cell
  constructor
  · exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hp.le).trans_eq hz
  · have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((2:ℝ)^n * t)) hp
    rw [hz,add_mul,one_mul] at h
    exact h

lemma down_mono (n : ℕ) : Monotone (down n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cell_mono _ h)) (mesh_pos n).le

lemma down_tendsto {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => down n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n => t - mesh n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t) (f := atTop (α := ℕ))).sub mesh_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (down_bounds n ht).2.le) (fun n => (down_bounds n ht).1)

lemma cell_close {s t : ℝ} (n : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : dist s t < mesh n) :
    cell n s ≤ cell n t + 1 := by
  have h₁ := (down_bounds n hs).1
  have h₂ := (down_bounds n ht).2
  have h₃ := (abs_lt.mp (show |s-t| < mesh n from (Real.dist_eq s t) ▸ h)).2
  by_contra! he
  have hc : ((cell n t:ℝ)+2) * mesh n ≤ (cell n s:ℝ)*mesh n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast show cell n t + 2 ≤ cell n s by omega)
      (mesh_pos _).le
  unfold down at h₁ h₂
  linarith

@[simp] lemma stage_zero (n : ℕ) (ω : Sample) : stage n ω 0 = 0 := by
  simp [stage,point,cell_zero]

@[fun_prop] lemma measurable_stage (n : ℕ) (t : ℝ) : Measurable (fun ω => stage n ω t) :=
  measurable_noise _

lemma point_cov_of_le (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    cov (point n s) (point n t) = down n s := prefixVec_cov_of_le n (cell_mono _ hst)

lemma point_cov_of_ge (n : ℕ) {s t : ℝ} (hst : t ≤ s) :
    cov (point n s) (point n t) = down n t := by rw [cov_symm,point_cov_of_le _ hst]

end
end FirstBatch.IV.Wiener
