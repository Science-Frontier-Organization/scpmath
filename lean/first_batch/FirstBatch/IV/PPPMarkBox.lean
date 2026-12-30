import FirstBatch.IV.PPPMark

/-! # The continuous rectangles and their uniform location laws, (5.2) and (5.18) -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Real Set
open scoped Classical NNReal ENNReal
noncomputable section

variable {b i j : ℕ} {p : Plane}

def cell (b i : ℕ) := Ico (clock b i) (clock b (i+1))
def box (b i j : ℕ) : Set Plane := cell b j ×ˢ cell b i
def target (b i j : ℕ) : ℝ := width b j * width b i

lemma box_measurable (b i j : ℕ) : MeasurableSet (box b i j) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma target_nonneg (b i j : ℕ) : 0 ≤ target b i j :=
  mul_nonneg (width_nonneg _ _) (width_nonneg _ _)

lemma target_pos (hb : 0 < b) (i j : ℕ) : 0 < target b i j :=
  mul_pos (width_pos hb _) (width_pos hb _)

lemma box_volume (b i j : ℕ) : volume (box b i j) = ENNReal.ofReal (target b i j) := by
  rw [box,cell,cell,PPP.volume_rectangle,volume_Ico,volume_Ico,target,
    ENNReal.ofReal_mul (width_nonneg _ _)]
  rfl

lemma box_finite (b i j : ℕ) : volume (box b i j) ≠ ⊤ := by
  rw [box_volume]
  exact ENNReal.ofReal_ne_top

lemma box_pos (hb : 0 < b) (i j : ℕ) : 0 < volume (box b i j) := by
  rw [box_volume]
  exact ENNReal.ofReal_pos.mpr (target_pos hb i j)

lemma box_area (b i j : ℕ) : volume.real (box b i j) = target b i j := by
  rw [Measure.real,box_volume,ENNReal.toReal_ofReal (target_nonneg _ _ _)]

lemma box_valid (hji : j < i) (hp : p ∈ box b i j) :
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < clock b (i+1) :=
  ⟨(clock_nonneg b j).trans hp.1.1,
    hp.1.2.trans_le ((clock_mono b hji).trans hp.2.1),hp.2.2⟩

def locate (b : ℕ) (x : ℝ) : ℕ := ⌊x^2 / (4*(b:ℝ))⌋₊
def label (b : ℕ) (p : Plane) : ℕ := locate b p.1

lemma locate_measurable (b : ℕ) : Measurable (locate b) :=
  (Nat.floor_mono.measurable : Measurable (fun x : ℝ => ⌊x⌋₊)).comp
    ((measurable_id.pow_const 2).div_const _)

lemma label_measurable (b : ℕ) : Measurable (label b) :=
  (locate_measurable b).comp measurable_fst

lemma locate_cell (hb : 0 < b) {x : ℝ} (hx : x ∈ cell b i) : locate b x = i := by
  have h₀ := (clock_nonneg b i).trans hx.1
  rw [locate,Nat.floor_eq_iff (by positivity),le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor
  · rw [mul_comm,← clock_sq]
    exact pow_le_pow_left₀ (clock_nonneg b i) hx.1 _
  · rw [mul_comm ((i:ℝ)+1),← Nat.cast_one (R := ℝ),← Nat.cast_add,← clock_sq]
    exact pow_lt_pow_left₀ hx.2 h₀ (by decide)

lemma label_box (hb : 0 < b) (hp : p ∈ box b i j) : label b p = j := locate_cell hb hp.1

lemma box_disjoint (hb : 0 < b) {r s : ℕ × ℕ} (hne : r ≠ s) :
    Disjoint (box b r.1 r.2) (box b s.1 s.2) := by
  refine Set.disjoint_left.mpr fun p h₁ h₂ => hne (Prod.ext ?_ ?_)
  · exact (locate_cell hb h₁.2).symm.trans (locate_cell hb h₂.2)
  · exact (locate_cell hb h₁.1).symm.trans (locate_cell hb h₂.1)

def uniform (b i j : ℕ) : Measure Plane :=
  if 0 < b then (volume (box b i j))⁻¹ • volume.restrict (box b i j)
  else Measure.dirac 0

instance uniform_prob (b i j : ℕ) : IsProbabilityMeasure (uniform b i j) where
  measure_univ := by
    unfold uniform
    split
    next hb =>
      rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
        ENNReal.inv_mul_cancel (box_pos hb i j).ne' (box_finite _ _ _)]
    next => simp

lemma uniform_apply (hb : 0 < b) (i j : ℕ) (D : Set Plane) :
    (uniform b i j) D = (volume (box b i j))⁻¹ * volume (D ∩ box b i j) := by
  rw [uniform,if_pos hb,Measure.smul_apply,Measure.restrict_apply' (box_measurable _ _ _),
    smul_eq_mul]

lemma target_uniform (hb : 0 < b) (i j : ℕ) (D : Set Plane) :
    target b i j * (uniform b i j).real D = volume.real (D ∩ box b i j) := by
  rw [Measure.real,uniform_apply hb,ENNReal.toReal_mul,ENNReal.toReal_inv,
    box_volume,ENNReal.toReal_ofReal (target_nonneg _ _ _),← mul_assoc,
    mul_inv_cancel₀ (target_pos hb _ _).ne',one_mul,Measure.real]

lemma uniform_box (hb : 0 < b) (i j : ℕ) :
    ∀ᵐ p ∂uniform b i j, p ∈ box b i j := by
  rw [ae_iff,uniform_apply hb,show {p | p ∉ box b i j} ∩ box b i j = ∅ from compl_inter_self _,
    measure_empty,mul_zero]

lemma uniform_null (hb : 0 < b) (i j : ℕ) {D : Set Plane} (hd : volume D = 0) :
    uniform b i j D = 0 := by
  rw [uniform_apply hb,measure_mono_null inter_subset_left hd,mul_zero]

end
end FirstBatch.IV.Poisson.Marked
