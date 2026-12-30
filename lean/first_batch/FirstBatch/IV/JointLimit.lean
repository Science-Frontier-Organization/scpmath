import FirstBatch.IV.MainLocal

/-! # Marginals and the negligible exceptional set in the path transfer -/

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Grid Slot

variable {b n : ℕ} {P : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)} {R : ℝ}

lemma Coupling.grid_measure (h : Coupling n R P Q) (s : Set Config) :
    Q.toMeasure {z | z.fine ∈ s} = (fineLaw b n).toMeasure s := by
  rw [FiniteLaw.toMeasure_apply,FiniteLaw.toMeasure_apply]
  exact congrArg ENNReal.ofReal (h.grid (fun S => if S ∈ s then 1 else 0))

lemma Coupling.pointer_measure (h : Coupling n R P Q) {s : Set (Sample b)}
    (hs : MeasurableSet s)
    (he : ∀ x y : Sample b, (∀ e ∈ FirstBatch.IV.slots b n, x e = y e) → (x ∈ s ↔ y ∈ s)) :
    Q.toMeasure {z | target z.x ∈ s} = pointerLaw b s := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,FiniteLaw.toMeasure_real,← integral_indicator_one hs]
  have eq := h.pointer (s.indicator (fun _ => 1)) (by
    intro x y e
    simp only [Set.indicator,he x y e])
  exact eq

lemma Coupling.main_measure (h : Coupling n R P Q) (μ σ : ℝ) {E : Set Trajectory}
    (he : UniformOpen (Set.Icc 0 1) E) :
    Q.toMeasure {z | mainPath (path z.x) μ σ n ∈ E} =
      pointerLaw b {ω | mainPath (history ω) μ σ n ∈ E} := by
  apply h.pointer_measure (mainPath_measurable b n μ σ he)
  intro x y e
  have hh : Set.EqOn (mainPath (history x) μ σ n) (mainPath (history y) μ σ n)
      (Set.Icc 0 1) := by
    intro t ht
    unfold mainPath
    rw [L_congr_prefix e (div_floor_le n ht)]
  exact ⟨fun hx => he.congr hx hh, fun hy => he.congr hy hh.symm⟩

lemma Coupling.bad_le (h : Coupling n (rangeLimit b n) P Q) :
    Q.prob (fun z => ¬ good b n z) ≤
      Q.avg (totalError n (rangeLimit b n)) / (ell n)^6 := by
  rw [le_div_iff₀ (pow_pos (ell_pos n) _),FiniteLaw.prob,← FiniteLaw.avg_mul_const]
  apply Q.avg_mono
  intro z hz
  simp only [good,h.support z hz,true_and]
  split
  · rename_i h
    exact (one_mul _).trans_le (lt_of_not_ge h).le
  · exact (zero_mul _).trans_le (totalError_nonneg _ _ _)

lemma ell_tendsto : Tendsto ell atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp h)

lemma bad_tendsto {P : ℕ → FiniteLaw (State b)} {Q : ℕ → FiniteLaw (Joint b)}
    (h : ∀ n, Coupling n (rangeLimit b n) (P n) (Q n))
    (hb : 0 < b) :
    Tendsto (fun n => (Q n).toMeasure {z | ¬ good b n z}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbnd⟩ := total_bound b 1
  have ht : Tendsto (fun n => C / ell n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ell_tendsto
  have hu : Tendsto (fun n => (Q n).prob (fun z => ¬ good b n z)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => FiniteLaw.prob_nonneg _ _) ?_
    intro n
    refine (h n).bad_le.trans ?_
    have hm := ((h n).total_moment hb (show 0 < 1 by decide)).trans (hbnd n).2
    simp only [pow_one,Nat.mul_one] at hm
    have hu : (Q n).avg (totalError n (rangeLimit b n)) ≤ C*(ell n)^5 := hm
    apply (div_le_div_of_nonneg_right hu (pow_pos (ell_pos n) 6).le).trans
    have he := ell_pos n
    exact le_of_eq (by dsimp only; field_simp; ring)
  simp only [FiniteLaw.toMeasure_apply,Set.mem_setOf_eq]
  simpa using ENNReal.tendsto_ofReal hu

end
end FirstBatch.IV.ClockGrid
