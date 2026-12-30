import FirstBatch.IV.CLTReplace

/-! # IV §§4.1–4.2. Scalar CLT for a window of moving integer length -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {N M L : ℕ → ℕ} {μ v s t : ℝ} {f : ℝ → ℝ}

lemma div_sqrt_limit (c : ℝ) :
    Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝 0) := by
  simpa only [one_div,Real.sqrt_inv,Real.sqrt_zero,mul_zero,one_mul,div_eq_mul_inv]
    using (tendsto_one_div_atTop_nhds_zero_nat.sqrt.const_mul c)

theorem scalar_limit (h : Absolute μ v) (hf : Test f)
    (hn : Tendsto N atTop atTop) (hM : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    (hl : ∀ i, L i ≤ N i) (ht : 0 ≤ t)
    (hr : Tendsto (fun i => (L i:ℝ) / N i) atTop (𝓝 t)) :
    Tendsto (fun i => (law (M i) (L i)).avg
      (fun S => f (scaled μ v (N i) (L i) (F S)))) atTop (𝓝 (∫ z, f z ∂normal t)) := by
  obtain ⟨K,hk⟩ := hf.taylor
  obtain ⟨A,ha,hg⟩ := centered_moments 3
  have hb : Tendsto (fun j : ℕ => 2 * cubic K A v * Real.sqrt (2/(j:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat 2).sqrt.const_mul (2 * cubic K A v))
  have hc := normal_continuity (fun _ => by positivity) ht hr hf.smooth.continuous hf.bounded
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hb'⟩ := ((eventually_gt_atTop 0).and
    (hb.eventually (gt_mem_nhds h₃))).exists
  have he := (div_sqrt_limit (j*overhead K v)).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop j),he.eventually (gt_mem_nhds h₃),
    (Metric.tendsto_nhds.mp hc (ε/3) h₃)] with i hi hi' hc'
  have a := quantitative_clt h hk hg ha (hM i) (hd i) hj hi (hl i) 0
  simp only [windowAvg,gaussAvg,zero_add] at a
  simp only [Function.comp_apply,Real.dist_eq] at hi' hc' ⊢
  exact (abs_triangle a hc'.le).trans_lt (by linarith)

def meshTime (n : ℕ) (s : ℝ) := ⌊(n:ℝ)*s⌋₊

lemma mesh_mono (n : ℕ) : Monotone (meshTime n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

@[simp] lemma mesh_zero (n : ℕ) : meshTime n 0 = 0 := by simp [meshTime]
@[simp] lemma mesh_one (n : ℕ) : meshTime n 1 = n := by simp [meshTime]

lemma mesh_le (n : ℕ) (ht : t ≤ 1) : meshTime n t ≤ n :=
  (mesh_mono n ht).trans_eq (mesh_one n)

lemma mesh_gap {n : ℕ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (↑(meshTime n t - meshTime n s : ℕ):ℝ) < n*(t-s)+1 := by
  rw [Nat.cast_sub (mesh_mono n hst)]
  unfold meshTime
  linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hs.trans hst)),
    Nat.lt_floor_add_one ((n:ℝ)*s)]

lemma mesh_limit (hn : Tendsto N atTop atTop) (ht : 0 ≤ t) :
    Tendsto (fun i => (meshTime (N i) t:ℝ) / N i) atTop (𝓝 t) := by
  have h₁ : Tendsto (fun i => t - 1/(N i:ℝ)) atTop (𝓝 t) := by
    simpa only [Function.comp_def,sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.comp hn) (a := t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have h : (0:ℝ) < N i := by positivity
    rw [le_div_iff₀ h,sub_mul,div_mul_cancel₀ _ h.ne']
    unfold meshTime
    linarith [Nat.lt_floor_add_one ((N i:ℝ)*t)]
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (by positivity)

lemma mesh_gap_limit (hn : Tendsto N atTop atTop) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun i => (↑(meshTime (N i) t - meshTime (N i) s:ℕ):ℝ) / N i)
      atTop (𝓝 (t-s)) := by
  simp only [Nat.cast_sub (mesh_mono _ hst),sub_div]
  exact (mesh_limit hn (hs.trans hst)).sub (mesh_limit hn hs)


end
end FirstBatch.IV.Grid
