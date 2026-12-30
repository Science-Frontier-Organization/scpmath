import FirstBatch.IV.WindowVariance

/-! # Binomial expansion for independent centered windows, (3.25)–(3.26) -/

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s t : ℝ} {X Y : Ω → ℝ} {k : ℕ}

def signedMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) := ∫ ω, X ω ^ k ∂P
def absoluteMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) := ∫ ω, |X ω| ^ k ∂P
def centerM (P : Measure Ω) (A : ℕ → Ω → Cloud) (s : ℝ) :=
  absoluteMoment P (centered P (front A s))
def centerSigned (P : Measure Ω) (A : ℕ → Ω → Cloud) (s : ℝ) :=
  signedMoment P (centered P (front A s))

omit [IsProbabilityMeasure P] in
lemma pow_integrable_abs (hx : Integrable (fun ω => X ω ^ k) P) :
    Integrable (fun ω => |X ω| ^ k) P := by simpa only [abs_pow] using hx.abs

lemma sub_power (hx : AEMeasurable X P) (hi : Integrable (fun ω => X ω ^ k) P) (a : ℝ) :
    Integrable (fun ω => (X ω-a)^k) P ∧
    absoluteMoment P (fun ω => X ω-a) k ≤ 2^k * (absoluteMoment P X k + |a|^k) := by
  have hm := ((hx.sub_const a).pow_const k).aestronglyMeasurable
  have hu := pow_integrable_abs hi
  have hv : Integrable (fun ω => |X ω|^k + |a|^k) P := hu.add (integrable_const _)
  have hw := hv.const_mul ((2:ℝ)^k)
  have he : Integrable (fun ω => (X ω-a)^k) P := by
    refine hw.mono' hm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact abs_sub_pow_le _ _ _
  refine ⟨he,(integral_mono (pow_integrable_abs he) hw
    (fun ω => abs_sub_pow_le (X ω) a k)).trans ?_⟩
  rw [integral_const_mul,integral_add hu (integrable_const _),integral_const]
  simp [measureReal_def,absoluteMoment]

lemma centered_power (hx : AEMeasurable X P) (hi : Integrable (fun ω => X ω ^ k) P) :
    Integrable (fun ω => centered P X ω ^ k) P :=
  (sub_power hx hi _).1

omit [IsProbabilityMeasure P] in
lemma centered_ident {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {Z : Γ → ℝ}
    (h : IdentDistrib X Z P Q) :
    IdentDistrib (centered P X) (centered Q Z) P Q := by
  unfold centered
  rw [h.integral_eq]
  exact h.comp (u := fun x => x - ∫ ω, Z ω ∂Q) (measurable_id.sub measurable_const)

omit [IsProbabilityMeasure P] in
lemma expansion (h : IndepFun X Y P) (hx : ∀ k : ℕ, Integrable (fun ω => X ω^k) P)
    (hy : ∀ k : ℕ, Integrable (fun ω => Y ω^k) P) (k : ℕ) :
    Integrable (fun ω => (X ω+Y ω)^k) P ∧
    signedMoment P (X+Y) k =
      ∑ i ∈ range (k+1), (signedMoment P X i * signedMoment P Y (k-i)) * (k.choose i:ℝ) := by
  let term (i : ℕ) (ω : Ω) :=
    X ω ^ i * Y ω ^ (k-i) * (k.choose i:ℝ)
  have hi (i) : IndepFun (fun ω => X ω^i) (fun ω => Y ω^(k-i)) P :=
    by
      have mf : Measurable (fun x : ℝ => x^i) := measurable_id.pow_const _
      have mg : Measurable (fun x : ℝ => x^(k-i)) := measurable_id.pow_const _
      have hh := h.comp mf mg
      exact hh
  have ht (i) : Integrable (term i) P :=
    ((hi i).integrable_mul (hx i) (hy _)).mul_const _
  constructor
  · simp only [add_pow]
    exact integrable_finset_sum _ fun i _ => ht i
  · have he (ω : Ω) : (X+Y) ω^k = ∑ i ∈ range (k+1), term i ω := add_pow _ _ _
    unfold signedMoment
    simp_rw [he]
    rw [integral_finset_sum _ fun i _ => ht i]
    refine sum_congr rfl fun i _ => ?_
    unfold term
    rw [integral_mul_const]
    exact congrArg (· * (k.choose i:ℝ)) ((hi i).integral_mul_of_integrable (hx i) (hy _))

theorem Process.equation325 (h : Process P A volume) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      centerM P A t k ≤ C * Real.sqrt t ^ k := by
  obtain ⟨_,_,g,_⟩ := Grid.absolute_rates
  obtain ⟨C,hC,hc⟩ := h.centered_moments g k
  exact ⟨C,hC,fun t ht => (hc t ht).2⟩

lemma Process.front_power (h : Process P A volume) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => centered P (front A t) ω^k) P :=
  centered_power (h.F_coord t) (h.integrable_F_pow t k).1

theorem Process.equation326 (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    let U := centered P (front A s) + centered P (rear A s t)
    Integrable (fun ω => U ω^k) P ∧
    signedMoment P U k =
      ∑ i ∈ range (k+1), (centerSigned P A s i * centerSigned P A t (k-i)) *
        (k.choose i:ℝ) := by
  have hi : IndepFun (front A s) (rear A s t) P := h.logZ_indep intensity_volume le_rfl
  have hh : IndepFun (centered P (front A s)) (centered P (rear A s t)) P :=
    hi.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hu := expansion hh (h.front_power s) (fun i =>
    centered_power (h.logZ_measurable_aes s (s+t)) (h.logZ_integrable_pow intensity_volume hs _ i)) k
  have he := centered_ident (h.logZ_shift h hs ht)
  refine ⟨hu.1,hu.2.trans (sum_congr rfl fun i _ => ?_)⟩
  have hp := (he.comp (u := fun x => x^(k-i)) (measurable_id.pow_const _)).integral_eq
  exact congrArg (fun y => centerSigned P A s i * y * (k.choose i:ℝ)) hp

lemma centerSigned_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Ω → Cloud) (s : ℝ) : centerSigned P A s 0 = 1 := by
  simp [centerSigned,signedMoment,measureReal_def]

lemma Process.centerSigned_one (h : Process P A volume) (s : ℝ) :
    centerSigned P A s 1 = 0 := by
  unfold centerSigned signedMoment centered front
  simp only [pow_one]
  rw [integral_sub (h.integrable_F _) (integrable_const _),integral_const]
  simp [measureReal_def]

lemma centerSigned_even (P : Measure Ω) (A : ℕ → Ω → Cloud) (s : ℝ) (hk : Even k) :
    centerSigned P A s k = centerM P A s k := by
  simp only [centerSigned,centerM,signedMoment,absoluteMoment,hk.pow_abs]

end
end FirstBatch.IV.Poisson
