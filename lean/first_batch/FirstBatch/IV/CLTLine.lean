import FirstBatch.IV.CLTUniform

/-! # IV §4.3. Piecewise-linear interpolation on the unit-time grid -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d k : ℕ} {t : ℝ}

def ramp (d i : ℕ) (t : ℝ) := min 1 (max 0 ((d:ℝ)*t - i))

/-- Continuous on the whole line, constant beyond the two end knots. -/
def interpolate (d : ℕ) (f : Trajectory) : Trajectory := fun t =>
  f 0 + ∑ i : Fin d, ramp d i.val t * (f (rightTime d i) - f (leftTime d i))

lemma continuous_interpolate (d : ℕ) (f : Trajectory) : Continuous (interpolate d f) := by
  unfold interpolate ramp
  fun_prop

lemma cell_bounds {i : Fin d} (ht : t ∈ Set.Icc (leftTime d i) (rightTime d i)) :
    (i.val:ℝ) ≤ d*t ∧ (d:ℝ)*t ≤ i.val+1 := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  unfold leftTime rightTime knot at ht
  rw [Set.mem_Icc,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),
    Nat.cast_add,Nat.cast_one,mul_comm t] at ht
  exact ht

lemma interpolate_cell (f : Trajectory) {i : Fin d}
    (ht : t ∈ Set.Icc (leftTime d i) (rightTime d i)) :
    interpolate d f t =
      (1 - ((d:ℝ)*t - i.val)) * f (leftTime d i) +
        ((d:ℝ)*t - i.val) * f (rightTime d i) := by
  obtain ⟨hl,hu⟩ := cell_bounds ht
  let z := diffVec (leftTime d) (rightTime d) f
  have row (j : Fin d) : ramp d j.val t * z j =
      (if j.val < i.val then z j else 0) +
        if j=i then ((d:ℝ)*t - i.val) * z i else 0 := by
    rcases lt_trichotomy j i with h|h|h
    · have h₁ : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      have h₂ : (1:ℝ) ≤ max 0 ((d:ℝ)*t-j.val) :=
        le_max_of_le_right (by linarith)
      simp [ramp,min_eq_left h₂,h.ne,(show j.val < i.val from h)]
    · subst j
      rw [ramp,max_eq_right (by linarith),min_eq_right (by linarith)]
      simp
    · have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      simp [ramp,max_eq_left (by linarith : (d:ℝ)*t - j.val ≤ 0),h.ne',
        not_lt_of_ge h.le]
  change f 0 + ∑ j : Fin d, ramp d j.val t * z j = _
  simp only [row,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  have e : partialSum i.val z = f (leftTime d i) - f 0 := by
    have h := prefix_sum (fun j => f (knot d j)) i.isLt.le
    dsimp only at h
    rw [show knot d 0 = 0 by simp [knot]] at h
    exact h
  change f 0 + (partialSum i.val z + _) = _
  rw [e]
  unfold z diffVec
  ring

lemma covered (hd : 0 < d) (ht : t ∈ interval) :
    ∃ i : Fin d, t ∈ Set.Icc (leftTime d i) (rightTime d i) := by
  obtain ⟨hl,hr⟩ := locate hd ht
  rcases (mesh_le d ht.2).eq_or_lt with e|e
  · rw [e,knot_end hd] at hl
    let i : Fin d := ⟨d-1,by omega⟩
    have h : rightTime d i = 1 := by
      unfold rightTime
      rw [show i.val + 1 = d by unfold i; simp; omega,knot_end hd]
    exact ⟨i,(uniform_inside d i).2.1.le.trans (h.trans_le hl),ht.2.trans_eq h.symm⟩
  · exact ⟨⟨meshTime d t,e⟩,hl,hr.le⟩

lemma interpolate_knot (hd : 0 < d) (f : Trajectory) (hk : k ≤ d) :
    interpolate d f (knot d k) = f (knot d k) := by
  have hp : (0:ℝ) < d := by positivity
  have e : (d:ℝ) * knot d k = k := mul_div_cancel₀ _ hp.ne'
  rcases hk.eq_or_lt with rfl|hk
  · let i : Fin k := ⟨k-1,by omega⟩
    have h : rightTime k i = knot k k := by
      unfold rightTime
      rw [show i.val+1=k by unfold i; simp; omega]
    have u : (k:ℝ) - i.val = 1 := by
      rw [sub_eq_iff_eq_add,add_comm]
      exact_mod_cast (show k=i.val+1 by unfold i; simp; omega)
    rw [interpolate_cell f (i := i) ⟨(uniform_inside _ _).2.1.le.trans_eq h,h.ge⟩,e,u,h]
    ring
  · let i : Fin d := ⟨k,hk⟩
    rw [interpolate_cell f (i := i) (t := knot d k) ⟨le_rfl,(uniform_inside _ i).2.1.le⟩,e]
    simp [i,leftTime]


end
end FirstBatch.IV.Grid
