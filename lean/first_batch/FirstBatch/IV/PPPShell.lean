import FirstBatch.IV.Process
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Triangular windows and their probability kernels

The construction works for every intensity between area and twice area.
Each horizontal layer has positive finite mass. Its normalized restriction
has diffuse first and second coordinates. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory Real Set
open scoped Classical ENNReal NNReal
noncomputable section

structure Source where
  μ : Measure Plane
  spec : Intensity μ

def shell (n : ℕ) : Set Plane := triangle (n+1) \ triangle n

lemma measurable_triangle (N : ℕ) : MeasurableSet (triangle N) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

lemma measurable_shell (n : ℕ) : MeasurableSet (shell n) :=
  (measurable_triangle _).diff (measurable_triangle _)

lemma triangle_mono : Monotone triangle := by
  intro m n h p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.trans_le (Nat.cast_le.mpr h)⟩

lemma triangle_zero : triangle 0 = ∅ := by
  apply Set.eq_empty_of_forall_not_mem
  rintro p ⟨hp,hq,ht⟩
  simp only [Nat.cast_zero] at ht
  exact (not_lt.mpr (hp.trans hq.le)) ht

lemma shell_height (n : ℕ) {p : Plane} (hp : p ∈ shell n) :
    (n:ℝ) ≤ p.2 ∧ p.2 < ((n+1:ℕ):ℝ) :=
  ⟨le_of_not_gt fun h => hp.2 ⟨hp.1.1,hp.1.2.1,h⟩,hp.1.2.2⟩

lemma volume_rectangle (s t : Set ℝ) :
    (volume : Measure Plane) (s ×ˢ t) = volume s * volume t := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]

lemma area_finite (N : ℕ) : (volume : Measure Plane) (triangle N) ≠ ∞ := by
  have h : triangle N ⊆ Ico (0:ℝ) N ×ˢ Ico (0:ℝ) N := by
    intro p hp
    exact ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,hp.1.trans hp.2.1.le,hp.2.2⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono h)
  rw [volume_rectangle,volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma area_shell_pos (n : ℕ) : 0 < (volume : Measure Plane) (shell n) := by
  have h : Ico (0:ℝ) (1/2) ×ˢ Ioo ((n:ℝ)+1/2) ((n:ℝ)+1) ⊆ shell n := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hp
    refine ⟨⟨ha,by linarith [Nat.cast_nonneg (α := ℝ) n],by simpa using hd⟩,?_⟩
    intro h'
    linarith [h'.2.2]
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [volume_rectangle,volume_Ico,volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'

variable (S : Source)

lemma triangle_finite (N : ℕ) : S.μ (triangle N) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (S.spec.2 (triangle N))
  rw [two_smul,Measure.add_apply]
  exact ENNReal.add_ne_top.mpr ⟨area_finite N,area_finite N⟩

lemma shell_finite (n : ℕ) : S.μ (shell n) ≠ ∞ :=
  ne_top_of_le_ne_top (triangle_finite S _) (measure_mono diff_subset)

lemma shell_pos (n : ℕ) : 0 < S.μ (shell n) := (area_shell_pos n).trans_le (S.spec.1 _)

lemma null_of_volume_null {D : Set Plane} (hD : volume D = 0) : S.μ D = 0 := by
  apply le_zero_iff.mp
  exact (S.spec.2 D).trans_eq (by rw [two_smul,Measure.add_apply,hD,zero_add])

lemma shell_sum (N : ℕ) (D : Set Plane) (mD : MeasurableSet D) :
    (∑ n ∈ Finset.range N, S.μ.real (D ∩ shell n)) = S.μ.real (D ∩ triangle N) := by
  induction N with
  | zero => simp [triangle_zero]
  | succ N ih =>
    have he : D ∩ triangle (N+1) = (D ∩ triangle N) ∪ (D ∩ shell N) := by
      ext p
      have h := @triangle_mono N (N+1) (Nat.le_succ N)
      simp only [shell,mem_inter_iff,mem_union,mem_diff]
      exact ⟨fun hp => (em (p ∈ triangle N)).elim (fun hx => Or.inl ⟨hp.1,hx⟩)
        (fun hx => Or.inr ⟨hp.1,hp.2,hx⟩),
        fun hp => hp.elim (fun hx => ⟨hx.1,h hx.2⟩) (fun hx => ⟨hx.1,hx.2.1⟩)⟩
    have hd : Disjoint (D ∩ triangle N) (D ∩ shell N) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2.2 h₁.2
    rw [Finset.sum_range_succ,ih,he,measureReal_union hd (mD.inter (measurable_shell N))
      (ne_top_of_le_ne_top (triangle_finite S N) (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top (shell_finite S N) (measure_mono inter_subset_right))]

def rate (n : ℕ) : ℝ≥0 := (S.μ (shell n)).toNNReal

def location (n : ℕ) : Measure Plane := (S.μ (shell n))⁻¹ • S.μ.restrict (shell n)

instance location_prob (n : ℕ) : IsProbabilityMeasure (location S n) where
  measure_univ := by
    rw [location,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel (shell_pos S n).ne' (shell_finite S n)]

lemma rate_location (n : ℕ) (D : Set Plane) :
    (rate S n : ℝ) * (location S n).real D = S.μ.real (D ∩ shell n) := by
  have hp := ENNReal.toReal_pos (shell_pos S n).ne' (shell_finite S n)
  rw [rate,ENNReal.coe_toNNReal_eq_toReal,Measure.real,location,Measure.smul_apply,
    Measure.restrict_apply' (measurable_shell n),smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,Measure.real]

lemma location_null {D : Set Plane} (hD : volume D = 0) (n : ℕ) : location S n D = 0 := by
  have hz := measure_mono_null (inter_subset_left (t := shell n)) (null_of_volume_null S hD)
  rw [location,Measure.smul_apply,Measure.restrict_apply' (measurable_shell n),hz,smul_zero]

lemma location_shell (n : ℕ) : ∀ᵐ p ∂location S n, p ∈ shell n := by
  rw [ae_iff,location,Measure.smul_apply,Measure.restrict_apply' (measurable_shell n)]
  have he : {p | p ∉ shell n} ∩ shell n = ∅ := compl_inter_self _
  rw [he,measure_empty,smul_zero]

lemma location_clear (n : ℕ) (u : ℝ) : ∀ᵐ p ∂location S n, p.1 ≠ u ∧ p.2 ≠ u := by
  have h₁ : ∀ᵐ p ∂location S n, p.1 ≠ u := by
    rw [ae_iff]
    simp only [not_not]
    apply location_null
    rw [show {p : Plane | p.1 = u} = ({u} : Set ℝ) ×ˢ (Set.univ : Set ℝ) by ext; simp]
    rw [volume_rectangle,measure_singleton,zero_mul]
  have h₂ : ∀ᵐ p ∂location S n, p.2 ≠ u := by
    rw [ae_iff]
    simp only [not_not]
    apply location_null
    rw [show {p : Plane | p.2 = u} = (Set.univ : Set ℝ) ×ˢ ({u} : Set ℝ) by ext; simp]
    rw [volume_rectangle,measure_singleton,mul_zero]
  exact h₁.and h₂

end
end FirstBatch.IV.Poisson.PPP
