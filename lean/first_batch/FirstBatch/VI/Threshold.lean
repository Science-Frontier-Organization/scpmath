import FirstBatch.VI.Linear

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Rates Phase6B.Boolean
noncomputable section

/-! The proved assertions about the infimum in §9(1). The endpoint
itself is deliberately left undecided. -/

def saturated : Set ℝ := {a | a ∈ Set.Icc (0:ℝ) 1 ∧ R id a = NL}

def threshold : ℝ := sInf saturated

theorem top_rate : R id 1 = NL := by
  have e : rate id 1 = id := by funext n; simp [rate]
  funext f
  rw [R,e]
  exact propext ⟨subset_NL _,full f⟩

theorem sat_top : (1:ℝ) ∈ saturated := ⟨⟨zero_le_one,le_rfl⟩,top_rate⟩

theorem sat_lower : BddBelow saturated := ⟨0,fun _ h => h.1.1⟩

theorem bounds_threshold :
    0 < 1/(den:ℝ) ∧ 1/(den:ℝ) < 1/((7*step:ℕ):ℝ) ∧
    1/((7*step:ℕ):ℝ) ≤ threshold ∧ threshold ≤ 1 := by
  have sm : 0 < (7 * step : ℕ) := Nat.mul_pos (by decide) Phase6B.Ports.step_pos
  have lt : (7 * step : ℕ) < den := by unfold den; omega
  refine ⟨one_div_pos.mpr (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) lt),
    one_div_lt_one_div_of_lt (by exact_mod_cast sm) (by exact_mod_cast lt),
    le_csInf ⟨1,sat_top⟩ ?_,csInf_le sat_lower sat_top⟩
  rintro a ⟨ha,eq⟩
  by_contra! bad
  obtain ⟨_,f,hf,lo⟩ := (theorem62_wide ha.1 bad bad.le).1
  exact lo (eq.symm ▸ subset_NL _ hf)

theorem before_threshold {a b : ℝ} (ha : 0 ≤ a) (h : a < threshold)
    (ab : a < b) : Phase7B.Proper (R id a) (R id b) := by
  refine ⟨rate_mono ab.le,?_⟩
  by_contra! bad
  have eq : R id a = R id b := funext fun f => propext ⟨rate_mono ab.le f,bad f⟩
  have m : a ∈ saturated :=
    ⟨⟨ha,h.le.trans bounds_threshold.2.2.2⟩,(corollary53 ha ab).1.mp eq⟩
  exact not_le.mpr h (csInf_le sat_lower m)

theorem after_threshold {b : ℝ} (hb : threshold < b) : R id b = NL := by
  obtain ⟨a,h,ab⟩ := exists_lt_of_csInf_lt (show saturated.Nonempty from ⟨1,sat_top⟩) hb
  exact ((corollary53 h.1.1 ab).1.mpr h.2).symm.trans h.2

#print axioms bounds_threshold
#print axioms before_threshold
#print axioms after_threshold
end
end FirstBatch.VI
