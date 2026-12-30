import FirstBatch.IV.PPPTiltLaw

/-! # The weighted process is Poisson in every observation window -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {N K : ℕ} {B : Set Plane} {s : ℝ}

omit [MeasurableSpace Ω] in
lemma tally_extend {ω : Ω} (hw : coherent A ω) (hB : B ⊆ triangle N) (hn : N ≤ K) :
    tally B (A N ω) = tally B (A K ω) := by
  rw [hw N K hn]
  unfold tally
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hB h.2).2.2⟩,h.2⟩⟩

theorem tilted_void_window (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s)
    (hk : level T ≤ K) (mB : MeasurableSet B) (hB : B ⊆ triangle K) :
    tilted P A T s {ω | emptyOn B (A K ω)} =
      ENNReal.ofReal (exp (-(intensity T s).real B)) := by
  let f := fun n : ℕ => ratio (volume.real (strip T)) s (n:ℝ)
  let U := {ω | emptyOn B (A K ω)}
  have wh := planar h intensity_volume K
  have hD : strip T ⊆ triangle K := (strip_subset T).trans (PPP.triangle_mono hk)
  have mD := strip_measurable T
  have hm : L A T s =ᵐ[P] fun ω => f (tally (strip T) (A K ω)) := by
    filter_upwards [h.consistent] with ω hw
    rw [L,M,count,tally_extend hw (strip_subset T) hk]
  have hh : Integrable (fun ω => f (tally (strip T \ B) (A K ω))) P ∧
      (∫ ω, f (tally (strip T \ B) (A K ω)) ∂P) =
        exp (s*(volume.real (strip T \ B) - volume.real (strip T))) :=
    wh.ratio_integral (mD.diff mB) (Set.diff_subset.trans hD) (volume.real (strip T)) hs
  have hU : P.real U = exp (-volume.real B) := by
    change (P {ω | avoids (A K ω) B}).toReal = _
    rw [h.void K B mB hB,ENNReal.toReal_ofReal (exp_pos _).le]
    rfl
  have he := wh.avoid_integral mD hD mB hB (g := f) hh.1
  have hf : volume B ≠ ⊤ := ne_top_of_le_ne_top (PPP.area_finite _) (measure_mono hB)
  rw [tilted,weighted_apply (L_nonneg _ _ _) (L_mean h T hs).1 (wh.avoid_measurable mB hB),
    integral_congr_ae (ae_restrict_of_ae hm),he,hh.2,hU,← exp_add,intensity_real T hs mB hf]
  have ha := measureReal_inter_add_diff mB (strip_finite T)
  rw [Set.inter_comm] at ha
  congr 2
  linarith only [congrArg (fun x => s*x) ha]

theorem tilted_void (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s)
    (mB : MeasurableSet B) (hB : B ⊆ triangle N) :
    tilted P A T s {ω | avoids (A N ω) B} = ENNReal.ofReal (exp (-(intensity T s).real B)) := by
  let K := max N (level T)
  have hn : N ≤ K := le_max_left _ _
  have hk : level T ≤ K := le_max_right _ _
  refine Eq.trans (measure_congr ?_) (tilted_void_window h T hs hk mB
    (hB.trans (PPP.triangle_mono hn)))
  filter_upwards [h.consistent.filter_mono (tilted_ac P A T s).ae_le] with ω hw
  change emptyOn B (A N ω) = emptyOn B (A K ω)
  rw [emptyOn_iff,emptyOn_iff,tally_extend hw hB hn]

/-- No appeal to a change-of-intensity theorem is needed. The avoidance
probabilities of the reweighted law identify the full process. -/
theorem tilted_process (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) :
    Process (tilted P A T s) A (intensity T s) where
  valid := h.valid.filter_mono (tilted_ac P A T s).ae_le
  consistent := h.consistent.filter_mono (tilted_ac P A T s).ae_le
  distinct := h.distinct.filter_mono (tilted_ac P A T s).ae_le
  clear u := (h.clear u).filter_mono (tilted_ac P A T s).ae_le
  measurable := h.measurable
  void _ _ mB hB := tilted_void h T hs mB hB

end
end FirstBatch.IV.Poisson.AddOne
