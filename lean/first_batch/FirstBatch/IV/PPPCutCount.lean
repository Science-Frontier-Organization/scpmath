import FirstBatch.IV.PPPCutWeights
import FirstBatch.IV.PPPMoments
import FirstBatch.IV.PPPCut

/-! # Real moments of the crossing count and the weighted summand -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical ENNReal NNReal
noncomputable section

def momentBound (p : ℝ) := p^p * Real.exp (2 * (Real.exp 1 - 1))
def scale (p : ℝ) := (momentBound p)^(p⁻¹)

lemma momentBound_pos {p : ℝ} (hp : 0 < p) : 0 < momentBound p :=
  mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _)

lemma scale_pos {p : ℝ} (hp : 0 < p) : 0 < scale p :=
  Real.rpow_pos_of_pos (momentBound_pos hp) _

lemma term_nonneg (s u t : ℝ) (C : Cloud) (k : Index) : 0 ≤ term s u t C k :=
  mul_nonneg (Nat.cast_nonneg _) (discount_pos _).le

lemma discount_le_one (n : ℕ) : discount n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t p : ℝ} {k : Index} {N : ℕ}
  (h : Process P A ρ) (hr : Intensity ρ) (h₀ : 0 ≤ s) (hn : t < N)

include h hr h₀ hn

theorem Nij_law (u : ℝ) (k : Index) :
    P.map (fun ω => Nij s u t (A N ω) k) = poissonMeasure (ρ (box s u t k)).toNNReal ∧
    ρ.real (box s u t k) ≤ 2 := by
  refine ⟨h.count_law hr (box_measurable ..) (box_subset h₀ hn _ _),?_⟩
  simpa [Measure.real] using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (box_mean s u t k hr)

theorem Nij_moment (u : ℝ) (k : Index) (hp : 0 < p) :
    Integrable (fun ω => (Nij s u t (A N ω) k:ℝ)^p) P ∧
    (∫ ω, (Nij s u t (A N ω) k:ℝ)^p ∂P) ≤ momentBound p := by
  obtain ⟨e,le⟩ := Nij_law h hr h₀ hn u k
  let f := fun ω => Nij s u t (A N ω) k
  let v := (ρ (box s u t k)).toNNReal
  have m : Measurable f := h.count_measurable (box_measurable ..) (box_subset h₀ hn _ _)
  have g : MeasurePreserving f P (poissonMeasure v) := ⟨m,e⟩
  have mg := PPP.poisson_mgf v 1
  have i : Integrable (fun ω => Real.exp (f ω:ℝ)) P := by
    simpa [Function.comp_def] using (g.integrable_comp mg.1.1).mpr mg.1
  have a : (∫ ω, Real.exp (f ω:ℝ) ∂P) = Real.exp ((v:ℝ)*(Real.exp 1 - 1)) := by
    rw [←integral_map m.aemeasurable
      (measurable_of_countable (fun n : ℕ => Real.exp (n:ℝ))).aestronglyMeasurable,g.map_eq]
    simpa using mg.2
  have j : Integrable (fun ω => (f ω:ℝ)^p) P := by
    refine (i.const_mul (p^p)).mono'
      (((measurable_of_countable (fun n : ℕ => (n:ℝ)^p)).comp m).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact rpow_le_exp (Nat.cast_nonneg _) hp
  refine ⟨j,(integral_mono j (i.const_mul (p^p)) fun ω =>
    rpow_le_exp (Nat.cast_nonneg _) hp).trans ?_⟩
  rw [integral_const_mul,a,momentBound]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num)))))
    (Real.rpow_nonneg hp.le _)

variable (hs : s ≤ u) (ht : u ≤ t) (hk : k ∈ bins s u t)
include hs ht hk

theorem term_moment (hp : 0 < p) :
    Integrable (fun ω => term s u t (A N ω) k ^ p) P ∧
    (∫ ω, term s u t (A N ω) k ^ p ∂P) ≤
      momentBound p * Real.exp (-decay p * ((k.1:ℝ)+k.2)) := by
  let f := fun ω => (Nij s u t (A N ω) k:ℝ)^p
  let g := fun ω => discount (Aij u (A N ω) k.1 k.2)^p
  have i : IndepFun f g P := (independent_box h h₀ hs ht hn hk hr).comp
    (measurable_of_countable (fun n : ℕ => (n:ℝ)^p))
    (measurable_of_countable (fun n => discount n ^ p))
  have a : Integrable f P := (Nij_moment h hr h₀ hn u k hp).1
  have b : Integrable g P := by
    have m : Measurable g := (measurable_of_countable (fun n => discount n ^ p)).comp
      (measured_Aij h h₀ hs ht hn hk)
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    unfold g
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (discount_pos _).le _)]
    exact Real.rpow_le_one (discount_pos _).le (discount_le_one _) hp.le
  have e : (fun ω => term s u t (A N ω) k ^ p) = fun ω => f ω * g ω := by
    funext ω
    exact Real.mul_rpow (Nat.cast_nonneg _) (discount_pos _).le
  rw [e,i.integral_mul' a.1 b.1]
  have d := eq311 h hr h₀ hs ht hn hk hp
  exact ⟨i.integrable_mul a b,mul_le_mul (Nij_moment h hr h₀ hn u k hp).2
    (d.1.trans d.2) (integral_nonneg fun _ => Real.rpow_nonneg (discount_pos _).le _)
      (momentBound_pos hp).le⟩

theorem eq312 (hp : 0 < p) :
    MemLp (fun ω => term s u t (A N ω) k) (ENNReal.ofReal p) P ∧
    eLpNorm (fun ω => term s u t (A N ω) k) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (scale p * Real.exp (-decay p * ((k.1:ℝ)+k.2) / p)) := by
  have i := term_moment h hr h₀ hn hs ht hk hp
  have h₁ := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hm : MemLp (fun ω => term s u t (A N ω) k) (ENNReal.ofReal p) P := by
    rw [←integrable_norm_rpow_iff (measured_term h h₀ hs ht hn hk).aestronglyMeasurable
      h₁ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
    simp_rw [Real.norm_of_nonneg (term_nonneg ..)]
    exact i.1
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm h₁ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_of_nonneg (term_nonneg ..)]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (term_nonneg ..) _) i.2
    (inv_nonneg.mpr hp.le)).trans_eq ?_)
  rw [Real.mul_rpow (momentBound_pos hp).le (Real.exp_pos _).le,
    ←Real.exp_mul,div_eq_mul_inv,scale]

end
end FirstBatch.IV.Poisson.Cut
