import FirstBatch.IV.ContinuousMixed

/-! # Perturbation by the centered cut and the real-time recurrence, (3.28)–(3.29) -/

open MeasureTheory Finset Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s t C B ε : ℝ} {k : ℕ}

lemma equation328 (k : ℕ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, |x+y|^k ≤ (1+ε)*|x|^k + B*|y|^k := by
  have h : Tendsto (fun u : ℝ => (1+u)^k) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    have h' : Continuous (fun u : ℝ => (1+u)^k) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨u,hu,hu'⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε)))).exists
  have hp : 0 < u := hu
  have hq : (1+u)^k ≤ 1+ε := le_of_lt hu'
  refine ⟨(1/u+1)^k,by positivity,fun x y => ?_⟩
  by_cases hy : |y| ≤ u*|x|
  · have h₁ : |x+y| ≤ (1+u)*|x| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
    rw [mul_pow]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
  · have hx : |x| ≤ 1/u * |y| := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
      linarith
    have h₁ : |x+y| ≤ (1/u+1)*|y| := by linarith [abs_add_le x y]
    refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
    rw [mul_pow]
    exact le_add_of_nonneg_left (by positivity)

theorem Process.center_residual (h : Process P A volume) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun ω => |centered P (residual A s t) ω|^k) P ∧
      absoluteMoment P (centered P (residual A s t)) k ≤ Grid.defectBound k := by
  have ht' : s ≤ s+t := le_add_of_nonneg_right ht
  have hi := h.integrable_defect_pow intensity_volume hs ht' k
  have hm := h.defect_measurable hs ht'
  have hu := h.defect_nonneg hs ht'
  have he : absoluteMoment P (residual A s t) k =
      ∫ ω, defect A ω 0 s (s+t) ^ k ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with ω hω
    exact congrArg (· ^ k) (abs_of_nonneg hω)
  have hc : |∫ ω, residual A s t ω ∂P| ≤ 129 := by
    unfold residual
    rw [abs_of_nonneg (integral_nonneg_of_ae hu)]
    exact h.defect_mean_le intensity_volume hs ht'
  have hx := sub_power hm hi (∫ ω, residual A s t ω ∂P)
  refine ⟨pow_integrable_abs hx.1,hx.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (he.trans_le (h.defect_moment intensity_volume hs ht' k))
    (pow_le_pow_left₀ (abs_nonneg _) hc k)) (by positivity)

theorem Process.perturb (h : Process P A volume) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hp : ∀ x y : ℝ, |x+y|^k ≤ (1+ε)*|x|^k + B*|y|^k) :
    centerM P A (s+s) k ≤
      (1+ε)*absoluteMoment P (halfSum P A s) k + B*Grid.defectBound k := by
  have hi := (h.equation326 hs hs k).1
  let X := halfSum P A s
  let Y := centered P (residual A s s)
  have ix : Integrable (fun ω => |X ω|^k) P := pow_integrable_abs hi
  have iy := h.center_residual hs hs k
  have ih := pow_integrable_abs (h.front_power (s+s) k)
  let Z := fun ω => (1+ε)*|X ω|^k + B*|Y ω|^k
  have iz : Integrable Z P := (ix.const_mul _).add (iy.1.const_mul _)
  refine (integral_mono ih iz ?_).trans ?_
  · intro ω
    rw [h.equation320 hs hs]
    exact hp _ _
  · unfold Z
    rw [integral_add (ix.const_mul _) (iy.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left iy.2 hB)

def growth (P : Measure Ω) (A : ℕ → Ω → Cloud) (k : ℕ) (C : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → centerM P A t k ≤ C * Real.sqrt t ^ k

/-- The only moment hypothesis is the bound two orders lower. -/
theorem Process.recurrence (h : Process P A volume) (hk : Even k) (hk' : 4 ≤ k)
    (hC : 0 ≤ C) (hc : growth P A (k-2) C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 2 ≤ t → centerM P A t k ≤
      2*(1+ε)*centerM P A (t/2) k + D*Real.sqrt t ^ k := by
  obtain ⟨B,hB,hp⟩ := equation328 k hε
  have hn := Grid.defectBound_nonneg k
  refine ⟨(1+ε)*(2^k*(1+C)^2)+B*Grid.defectBound k,by positivity,fun t ht => ?_⟩
  have hs : 1 ≤ t/2 := by linarith
  have hs' := zero_lt_one.trans_le hs
  have h₁ := h.equation327 hs' hk hk' hC (hc _ hs)
  have h₂ := h.perturb hs'.le hB hp
  rw [add_halves] at h₂
  have hu : Real.sqrt (t/2)^k ≤ Real.sqrt t ^ k :=
    pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt (by linarith)) _
  have hv : 1 ≤ Real.sqrt t ^ k := one_le_pow₀ (by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith)
  have hx := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+ε by positivity)
  have hy := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1+ε)*(2^k*(1+C)^2) by positivity)
  have hz := mul_le_mul_of_nonneg_left hv (mul_nonneg hB hn)
  linarith

theorem Process.equation329 (h : Process P A volume) {p : ℕ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 2 ≤ t → centerM P A t (2*p) ≤
      2*(1+ε)*centerM P A (t/2) (2*p) + D*t^p := by
  obtain ⟨C,hC,hc⟩ := h.equation325 (2*p-2)
  obtain ⟨D,hD,hd⟩ := h.recurrence (k := 2*p) (even_two_mul _) (by omega) hC hc hε
  refine ⟨D,hD,fun t ht => ?_⟩
  have he := hd t ht
  rwa [pow_mul,Real.sq_sqrt (by linarith)] at he

end
end FirstBatch.IV.Poisson
