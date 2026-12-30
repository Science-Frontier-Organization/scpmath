import FirstBatch.IV.WienerBound
import FirstBatch.IV.WienerGrid

/-! # Continuous versions from the dyadic step functions

The left-endpoint approximations need not be continuous. On the
probability-one event of small jumps, their uniform approximation
error and their oscillation on one mesh both go to zero. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory Finset Real Filter Topology Grid
noncomputable section

def small (ω : Sample) (n : ℕ) : Prop :=
  ∀ k < 2^n, |noise ω (increment n k)| ≤ decay^n

def path (ω : Sample) : Trajectory := fun t => limsup (fun n => stage n ω t) atTop

@[fun_prop] lemma measurable_path (t : ℝ) : Measurable (fun ω => path ω t) :=
  Measurable.limsup (fun n => measurable_stage n t)

@[simp] lemma path_zero (ω : Sample) : path ω 0 = 0 := by
  simp [path]

variable {ω : Sample} {n : ℕ} {s t : ℝ}

lemma stage_step (h : small ω (n+1)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (stage n ω t) (stage (n+1) ω t) ≤ decay^n := by
  unfold stage point
  rcases cell_succ n ht.1 with he|he
  · rw [he,prefixVec_refine,dist_self]
    exact pow_nonneg decay_pos.le _
  · have hz : 2 * cell n t < 2^(n+1) := by
      have hu := cell_mono (n+1) ht.2
      rw [he,cell_one] at hu
      omega
    rw [he,prefixVec_succ,prefixVec_refine,map_add,Real.dist_eq,
      sub_add_cancel_left,abs_neg]
    exact (h _ hz).trans (pow_le_pow_of_le_one decay_pos.le decay_lt.le (Nat.le_succ _))

lemma stage_near_of_le (h : small ω n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hδ : dist s t < mesh n) (hle : cell n s ≤ cell n t) :
    dist (stage n ω s) (stage n ω t) ≤ decay^n := by
  have hm := cell_close n ht.1 hs.1 (by rw [dist_comm]; exact hδ)
  unfold stage point
  rcases (show cell n t = cell n s ∨ cell n t = cell n s+1 by omega) with he|he
  · rw [he,dist_self]
    exact pow_nonneg decay_pos.le _
  · have hu := cell_mono n ht.2
    rw [he,cell_one] at hu
    rw [he,prefixVec_succ,map_add,Real.dist_eq,sub_add_cancel_left,abs_neg]
    exact h _ hu

lemma stage_near (h : small ω n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hδ : dist s t < mesh n) :
    dist (stage n ω s) (stage n ω t) ≤ decay^n := by
  rcases le_total (cell n s) (cell n t) with hle|hle
  · exact stage_near_of_le h hs ht hδ hle
  · rw [dist_comm]
    exact stage_near_of_le h ht hs (by rw [dist_comm]; exact hδ) hle

lemma step_tail (h : ∀ m ≥ n, small ω m) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    dist (stage (j+n) ω t) (stage (j+1+n) ω t) ≤ decay^n * decay^j := by
  rw [show j+1+n = j+n+1 by omega,mul_comm,← pow_add]
  exact stage_step (h _ (by omega)) ht

lemma stage_tendsto (h : Good ω) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => stage n ω t) atTop (𝓝 (path ω t)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hc : CauchySeq (fun j => stage (j+N) ω t) :=
    cauchySeq_of_le_geometric decay (decay^N) decay_lt (step_tail hN ht)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  have hu : Tendsto (fun n => stage n ω t) atTop (𝓝 a) := (tendsto_add_atTop_iff_nat N).mp ha
  rw [path,hu.limsup_eq]
  exact hu

lemma stage_bound (h : ∀ m ≥ n, small ω m) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (stage n ω t) (path ω t) ≤ 10 * decay^n := by
  have ht' := stage_tendsto (ω := ω) (eventually_atTop.mpr ⟨n,h⟩) ht
  have hb := dist_le_of_le_geometric_of_tendsto₀ decay (decay^n)
    (f := fun j => stage (j+n) ω t) decay_lt (step_tail h ht)
    ((tendsto_add_atTop_iff_nat n).mpr ht')
  simp only [zero_add] at hb
  exact hb.trans_eq (by unfold decay; ring)

lemma continuous_path (h : Good ω) : ContinuousOn (path ω) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hd : Tendsto (fun n : ℕ => 21 * decay^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le decay_lt).const_mul (21:ℝ)
  obtain ⟨n,hn,hε'⟩ := ((eventually_ge_atTop N).and (hd.eventually (gt_mem_nhds hε))).exists
  change 21 * decay^n < ε at hε'
  have ha : ∀ m ≥ n, small ω m := fun m hm => hN m (hn.trans hm)
  refine ⟨mesh n,mesh_pos n,?_⟩
  intro s hs hst
  have h₁ := stage_bound ha hs
  have h₂ := stage_bound ha ht
  have h₃ := stage_near (ha n le_rfl) hs ht hst
  rw [dist_comm] at h₁
  refine lt_of_le_of_lt (dist_triangle (path ω s) (stage n ω s) (path ω t)) ?_
  linarith only [h₁,h₂,h₃,dist_triangle (stage n ω s) (stage n ω t) (path ω t),hε']

end
end FirstBatch.IV.Wiener
