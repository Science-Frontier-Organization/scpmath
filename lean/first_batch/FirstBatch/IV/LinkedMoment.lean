import FirstBatch.IV.LiftJoint

/-! # Integer moments for the exact all-prefix Poisson coupling -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid Poisson

variable {b n k : ℕ} {D : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Cloud}
    {R : Measure (Extension b Ω)}

def discrepancy (b n : ℕ) (A : ℕ → Ω → Cloud) (w : Sample b × Ω) :=
  prefixMax (fun m => |L (history w.1) m - Poisson.F A w.2 (clock b (m+1))|) n

omit [MeasurableSpace Ω] in
lemma discrepancy_nonneg (b n : ℕ) (A : ℕ → Ω → Cloud) (w : Sample b × Ω) :
    0 ≤ discrepancy b n A w :=
  (abs_nonneg _).trans (le_prefixMax
    (fun m => |L (history w.1) m - Poisson.F A w.2 (clock b (m+1))|) (Nat.zero_le n))

lemma discrepancy_ae (p : Process P A volume) {T : Measure (Sample b × Ω)}
    (hp : MeasurePreserving Prod.snd T P) (n : ℕ) :
    AEMeasurable (discrepancy b n A) T := by
  apply prefixMax_ae
  intro m
  exact (((measurable_L _ m).comp measurable_fst).aemeasurable.sub
    ((p.F_coord _).comp_quasiMeasurePreserving hp.quasiMeasurePreserving)).abs

lemma Linked.discrepancy_bound (h : Linked n P A Q R) (hb : 0 < b)
    (hc : Coupling n (rangeLimit b n) D Q) :
    ∀ᵐ z ∂R, discrepancy b n A (forget z) ≤
      totalError n (rangeLimit b n) z.1.1 + prefixGap b n A z.2 := by
  filter_upwards [h.sample,h.points,h.finite.quasiMeasurePreserving.ae Q.ae_atoms]
    with z hs hp hz
  apply prefixMax_le
  intro m hm
  have h₁ := all_prefix hb (rangeLimit_nonneg b n) (hc.support z.1.1 hz) hm
  rw [hs m hm,hp] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁
    (le_prefixMax (fun m => |observed b n (meshCloud b n A z.2) m -
      Poisson.F A z.2 (clock b (m+1))|) hm))

lemma lift_integral {Γ : Type*} [MeasurableSpace Γ] {T : Measure Γ} {f : Γ → Ω} {X : Ω → ℝ}
    (hf : MeasurePreserving f T P) (hi : Integrable X P) :
    Integrable (fun z => X (f z)) T ∧ (∫ z, X (f z) ∂T) = ∫ x, X x ∂P := by
  refine ⟨(hf.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have hm : AEStronglyMeasurable X (T.map f) := hf.map_eq.symm ▸ hi.aestronglyMeasurable
  exact (integral_map hf.measurable.aemeasurable hm).symm.trans (by rw [hf.map_eq])

def jointBound (b n k : ℕ) := combine k (totalBound b n (depth n) k) (gapConstant k)

lemma joint_bound (b k : ℕ) : Bound logScale (5*k) (fun n => jointBound b n k) :=
  (total_bound b k).join (Bound.const _ _ (gapConstant_nonneg k)) k

theorem Linked.integer_bound [IsProbabilityMeasure P]
    (h : Linked n P A Q R) (hb : 0 < b) (p : Process P A volume)
    (hc : Coupling n (rangeLimit b n) D Q) (hk : 0 < k) :
    Integrable (fun w => discrepancy b n A w ^ k) (R.map forget) ∧
    (∫ w, discrepancy b n A w ^ k ∂R.map forget) ≤ jointBound b n k := by
  let X := fun z : Joint b => totalError n (rangeLimit b n) z ^ k
  let Y := fun ω => prefixGap b n A ω ^ k
  let Z := fun w => discrepancy b n A w ^ k
  have hi := lift_integral h.finite (Q.integrable X)
  have hj := lift_integral h.continuous (p.prefixGap_moment b n k).1
  have mx : AEStronglyMeasurable Z (R.map forget) :=
    ((discrepancy_ae p h.forget_law.2.2 n).pow_const k).aestronglyMeasurable
  let W := fun z : Extension b Ω => (2:ℝ)^k * (X z.1.1 + Y z.2)
  have iw : Integrable W R := (hi.1.add hj.1).const_mul _
  have hh : ∀ᵐ z ∂R, Z (forget z) ≤ W z := by
    filter_upwards [h.discrepancy_bound hb hc] with z hz
    have he := abs_add_pow_le (totalError n (rangeLimit b n) z.1.1) (prefixGap b n A z.2) k
    rw [abs_of_nonneg (add_nonneg (totalError_nonneg _ _ _) (prefixGap_nonneg _ _ _ _)),
      abs_of_nonneg (totalError_nonneg _ _ _),abs_of_nonneg (prefixGap_nonneg _ _ _ _)] at he
    exact (pow_le_pow_left₀ (discrepancy_nonneg _ _ _ _) hz k).trans he
  have hm := (forget_measurable b Ω).aemeasurable (μ := R)
  have iz : Integrable Z (R.map forget) := by
    rw [integrable_map_measure mx hm]
    apply iw.mono' (mx.comp_aemeasurable hm)
    filter_upwards [hh] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (Z ∘ forget) z from
      pow_nonneg (discrepancy_nonneg _ _ _ _) _)]
    exact hz
  refine ⟨iz,?_⟩
  rw [integral_map hm mx]
  refine (integral_mono_ae ((integrable_map_measure mx hm).mp iz) iw hh).trans ?_
  unfold W Y
  rw [integral_const_mul,integral_add hi.1 hj.1,hi.2,hj.2,FiniteLaw.integral_eq,jointBound,combine]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hc.total_moment hb hk) (p.prefixGap_moment b n k).2) (by positivity)

end
end FirstBatch.IV.ClockGrid
