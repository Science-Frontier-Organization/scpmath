import FirstBatch.III.Concentration
import FirstBatch.III.Testing

/-! # Confidence sample complexity with the exact public tables supplied -/

noncomputable section
open Real
namespace FirstBatch.III
variable {d m : ℕ} {ε δ : ℝ}

def sampleScale (d : ℕ) (ε δ : ℝ) := (Λ d / ε)^2 * log (1/δ)

def enough (c : Cost) (d : ℕ) (ε δ : ℝ) (m : ℕ) : Prop :=
  δ ∈ guarantees (fullRisk (m := m) (d := d) c (Loss.failure ε))

theorem enough_parity (hd : 1 ≤ d) (c : Cost) :
    enough c d ε δ m ↔
      δ ∈ guarantees (parityRisk (m := m) (d := d) c (Loss.failure ε)) := by
  unfold enough
  rw [(reduction hd m c _).1, (reduction hd m c _).2]

private theorem scale_facts (he : 0 < ε) (hu : ε ≤ Λ d / 8) (hδ : 0 < δ) (hv : δ ≤ 1/8) :
    0 < Λ d ∧ 0 < ε / Λ d ∧ ε / Λ d ≤ 1/8 ∧
    sampleScale d ε δ * (ε / Λ d)^2 = log (1/δ) ∧ 1 ≤ sampleScale d ε δ := by
  have hl : 0 < Λ d := by linarith
  refine ⟨hl,div_pos he hl,(div_le_iff₀ hl).mpr (by linarith),?_,?_⟩
  · unfold sampleScale
    field_simp
  · have h₁ : 8 ≤ Λ d / ε := (le_div_iff₀ he).mpr (by linarith)
    have h₂ : 1/2 ≤ log (1/δ) := by
      rw [one_div δ, log_inv]
      linarith [log_le_sub_one_of_pos hδ]
    have h₃ := mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ 2) h₂ (by norm_num) (sq_nonneg _)
    exact le_trans (by norm_num) h₃

theorem sample_upper (hd : 1 ≤ d) (c : Cost) (he : 0 < ε) (hu : ε ≤ Λ d / 8)
    (hδ : 0 < δ) (hv : δ ≤ 1/8) (hm : 8 * sampleScale d ε δ ≤ m) :
    enough c d ε δ m := by
  obtain ⟨hl,hh,hh',hs,_⟩ := scale_facts he hu hδ hv
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (ε/Λ d))
  rw [mul_assoc,hs] at h
  have hr := empirical_sufficient hl hh hh' hδ hv h
  rw [mul_div_cancel₀ _ hl.ne'] at hr
  unfold enough
  rw [(reduction hd m c _).1]
  exact hr

theorem sample_lower (hd : 1 ≤ d) (c : Cost) (he : 0 < ε) (hu : ε ≤ Λ d / 8)
    (hδ : 0 < δ) (hv : δ ≤ 1/8) (hm : enough c d ε δ m) :
    sampleScale d ε δ ≤ 216 * m := by
  obtain ⟨hl,hh,hh',hs,_⟩ := scale_facts he hu hδ hv
  unfold enough at hm
  rw [(reduction hd m c _).1, ← mul_div_cancel₀ ε hl.ne'] at hm
  apply le_of_mul_le_mul_right _ (pow_pos hh 2)
  rw [hs]
  exact empirical_necessary hl hh hh' hδ hv hm

/-- The last assertion of section 6.2. Both constants are absolute and the
integer sample size is a least element for both observation schemes. -/
theorem confidence_order (hd : 1 ≤ d) (c : Cost) (he : 0 < ε) (hu : ε ≤ Λ d / 8)
    (hδ : 0 < δ) (hv : δ ≤ 1/8) :
    ∃ m, IsLeast {j | enough c d ε δ j} m ∧
      IsLeast {j | δ ∈ guarantees (parityRisk (m := j) (d := d) c (Loss.failure ε))} m ∧
      sampleScale d ε δ / 216 ≤ m ∧ (m : ℝ) ≤ 9 * sampleScale d ε δ := by
  classical
  let k := ⌈8 * sampleScale d ε δ⌉₊
  have hk : enough c d ε δ k := sample_upper hd c he hu hδ hv (Nat.le_ceil _)
  have hx : ∃ m, enough c d ε δ m := ⟨k,hk⟩
  let m := Nat.find hx
  have hm : enough c d ε δ m := Nat.find_spec hx
  have hmin : ∀ j, enough c d ε δ j → m ≤ j := fun _ h => Nat.find_min' hx h
  refine ⟨m, ⟨hm, fun j hj => hmin j hj⟩,
    ⟨(enough_parity hd c).mp hm,fun j hj => hmin j ((enough_parity hd c).mpr hj)⟩,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 216)]
    linarith [sample_lower hd c he hu hδ hv hm]
  · have hs := (scale_facts he hu hδ hv).2.2.2.2
    have hc : (k : ℝ) < 8 * sampleScale d ε δ + 1 := Nat.ceil_lt_add_one (by linarith)
    have hmk : (m:ℝ) ≤ k := by exact_mod_cast hmin k hk
    linarith

end FirstBatch.III
