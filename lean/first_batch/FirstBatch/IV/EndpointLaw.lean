import FirstBatch.IV.Asymptotics
import FirstBatch.IV.PowerBounds

/-! # The Gaussian endpoint and the internal-vertex count -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {b n : ℕ} {μ σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

def NormalLimit {Γ : Type*} [MeasurableSpace Γ] (P : Measure Γ) [IsProbabilityMeasure P]
    (X : ℕ → Γ → ℝ) : Prop :=
  ∃ h : ∀ n, Measurable (X n),
    Tendsto (fun n => probabilityLaw (P.map (X n)) (isProbabilityMeasure_map (h n).aemeasurable))
      atTop (𝓝 (probabilityLaw (gaussianReal 0 1) inferInstance))

lemma normal_of_path {S : Set ℝ} {X : ℕ → Sample b → Trajectory}
    (hS : 1 ∈ S) (hB : StandardBrownian Q B 1)
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) S atTop (fun _ => pointerLaw b)
      X Q (fun ω => sqrtLimit (B ω)))
    (hm : ∀ n, Measurable (fun ω => X n ω 1)) :
    NormalLimit (pointerLaw b) (fun n ω => X n ω 1) := by
  have hv : Measurable (fun ω => sqrtLimit (B ω) 1) := by
    simpa [sqrtLimit] using hB.coord 1 (by simp)
  have hu := h.eval hS hm hv
  have he : Q.map (fun ω => sqrtLimit (B ω) 1) = gaussianReal 0 1 := by
    simpa [sqrtLimit] using hB.one
  have ha : probabilityLaw (Q.map (fun ω => sqrtLimit (B ω) 1))
      (isProbabilityMeasure_map hv.aemeasurable) =
      probabilityLaw (gaussianReal 0 1) inferInstance := Subtype.ext he
  exact ⟨hm,ha ▸ hu⟩

def internalValue (U : History b) (μ σ : ℝ) (n : ℕ) :=
  (Real.log (internal U n) - μ * Real.sqrt n) / (σ * fourthRoot n)

lemma internalValue_eq (U : History b) (hb : 0 < b) (μ σ : ℝ) (n : ℕ) :
    internalValue U μ σ n =
    (Real.log (((adder U n - 1) / b : ℕ) : ℝ) - μ*Real.sqrt n)/(σ * fourthRoot n) := by
  rw [internalValue,internal_eq U hb]

lemma internalValue_measurable (hb : 0 < b) (μ σ : ℝ) (n : ℕ) :
    Measurable (fun ω : Sample b => internalValue (history ω) μ σ n) := by
  simp_rw [internalValue_eq _ hb]
  exact (measurable_of_countable
    (fun m : ℕ => (Real.log (((m-1)/b : ℕ):ℝ)-μ*Real.sqrt n)/(σ*fourthRoot n))).comp
      (measurable_adder b n)

lemma internalValue_integrable (hb : 0 < b) (μ σ : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Integrable (fun ω : Sample b => f (internalValue (history ω) μ σ n)) (pointerLaw b) := by
  simp_rw [internalValue_eq _ hb]
  exact adder_integrable b n (fun m => f
    ((Real.log (((m-1)/b : ℕ):ℝ)-μ*Real.sqrt n)/(σ*fourthRoot n)))

def internalLoss (b : ℕ) (σ : ℝ) (n : ℕ) :=
  (Real.log b + 1)/(σ * fourthRoot n)

lemma internalLoss_small (b : ℕ) (σ : ℝ) :
    Tendsto (internalLoss b σ) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => fourthRoot n) atTop atTop :=
    fourthRoot_tendsto.comp tendsto_natCast_atTop_atTop
  exact ((tendsto_const_nhds (x := (Real.log b + 1)/σ)).div_atTop hh).congr
    (fun _ => by simp only [internalLoss,div_div])

lemma internal_compare (U : History b) (hb : 0 < b) (μ : ℝ) (hσ : 0 < σ) (hn : 0 < n) :
    |internalValue U μ σ n - mainPath U μ σ n 1| ≤ internalLoss b σ n := by
  have hh := mul_pos hσ (fourthRoot_pos (by positivity : 0 < (n:ℝ)))
  rw [internalValue,mainPath_one,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh,
    internalLoss]
  apply div_le_div_of_nonneg_right _ hh.le
  have hl := internal_log_error U hb hn
  have hb' := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have hn' : (1:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  rw [abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure Q] in
theorem internal_path (hb : 0 < b) (hσ : 0 < σ)
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) (Set.Icc 0 1) atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    PathLimit (Ω := fun _ : ℕ => Sample b) {1} atTop (fun _ => pointerLaw b)
      (fun n ω _ => internalValue (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω)) := by
  apply h.transfer_all
  apply Eventually.of_forall
  intro ω ε hε
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (internalLoss_small b σ).eventually (gt_mem_nhds (half_pos hε))] with n hn he x hx t ht
  obtain rfl : t = 1 := ht
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add
    ((internal_compare (history x) hb μ hσ hn).trans_lt he)
    (hx 1 (by simp))).trans_eq (add_halves ε))

theorem internal_bounded (hb : 0 < b) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) :
    BoundedMoments atTop (pointerLaw b)
      (fun n ω => internalValue (history ω) μ σ n) := by
  intro k
  obtain ⟨C,_,hc⟩ := h k
  refine ⟨2^k*(1+C),?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (internalLoss_small b σ).eventually (gt_mem_nhds zero_lt_one)] with n hn he
  refine ⟨internalValue_integrable hb μ σ n (fun x => |x|^k),?_⟩
  let X := fun ω : Sample b => mainPath (history ω) μ σ n 1
  let Y := fun ω : Sample b => internalValue (history ω) μ σ n
  have h₁ (ω : Sample b) : |Y ω|^k ≤ (2:ℝ)^k * (1 + |X ω|^k) := by
    have hu := abs_add_pow_le (Y ω-X ω) (X ω) k
    rw [sub_add_cancel] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_one₀ (abs_nonneg _) ((internal_compare _ hb μ hσ hn).trans he.le)) le_rfl)
      (by positivity))
  have hi := mainPath_integrable b n μ σ (fun x => |x|^k)
  refine (integral_mono (internalValue_integrable hb μ σ n (fun x => |x|^k))
    (((integrable_const (1:ℝ)).add hi).const_mul (2^k)) h₁).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hi,
    integral_const,measureReal_univ_eq_one,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc n hn)) (by positivity)

end
end FirstBatch.IV
