import FirstBatch.V.RealStopped
import FirstBatch.V.Counts

/-! # V, §6.2 — the number of completed rounds on the given space

The stopping rule uses the observed scalar costs. The proof embeds a
single cost as the diagonal pair (x,x) to reuse the change of space in §5.1.
No second observable or independent auxiliary randomization is required. -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → ℝ} {M h m a C : ℝ}

namespace Realized

/-- Common change of space for both the count and the stopped reward.
The equalities on paths hold simultaneously for all finite observation times. -/
theorem pair_transfer
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun i ω => (X i ω,Z i ω)) P)
    (hd : ∀ i, IdentDistrib (fun ω => (X i ω,Z i ω)) (fun ω => (X 0 ω,Z 0 ω)) P P)
    (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ h) (hm : 0 ≤ M) :
    ∃ (ν : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure ν),
      Cost (clip h) h ∧ MeasurePreserving (pairs X Z) P (iid ν) ∧
      IdentDistrib (X 0) (clip h) P ν ∧ IdentDistrib (Z 0) Prod.snd P ν ∧
      (∀ᵐ ω ∂P, N X M ω = done (clip h) M (pairs X Z ω) ∧
        IsGreatest {n | S X n ω ≤ M} (N X M ω) ∧
        ∀ n, N X M ω = n ↔ S X n ω ≤ M ∧ M < S X (n+1) ω) ∧
      IdentDistrib (W X Z M) (stopped (clip h) Prod.snd M) P (iid ν) := by
  obtain ⟨_,h₀⟩ := hx.exists
  have c := clip_cost (h₀.1.trans h₀.2)
  let U (i : ℕ) (ω : Ω) := (X i ω,Z i ω)
  have mu (i : ℕ) : Measurable (U i) := (mx i).prodMk (mz i)
  let ν := P.map (U 0)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map (mu 0).aemeasurable
  have first : MeasurePreserving (U 0) P ν := ⟨mu 0,rfl⟩
  have path : MeasurePreserving (pairs X Z) P (iid ν) :=
    path_law mu hi (fun i => (hd i).map_eq)
  have ha : ∀ᵐ ω ∂P, ∀ i, 1 ≤ X i ω ∧ X i ω ≤ h :=
    ae_all_iff.mpr fun i =>
      ((hd i).symm.comp measurable_fst).ae_mem_snd (t := Set.Icc 1 h) measurableSet_Icc hx
  refine ⟨ν,inferInstance,c,path,?_,pull first measurable_snd EventuallyEq.rfl,
    ha.mono (fun _ hw => count_eq c hm hw Z),?_⟩
  · apply pull first c.meas
    filter_upwards [hx] with ω hω
    exact (clip_eq hω).symm
  · apply pull path (c.meas_stopped hm measurable_snd)
    filter_upwards [ha] with ω hω
    rw [W,(count_eq c hm hω Z).1]
    rfl

/-- At budget m the count is a measurable, attained maximum. Its law is
the canonical count law for a cost with exactly the same marginal. -/
theorem count_transfer (mx : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ m) :
    1 ≤ m ∧ Measurable (N X m) ∧
    (∀ᵐ ω ∂P, IsGreatest {n | S X n ω ≤ m} (N X m ω) ∧
      1 ≤ N X m ω ∧ N X m ω ≤ ⌊m⌋₊ ∧
      ∀ n, N X m ω = n ↔ S X n ω ≤ m ∧ m < S X (n+1) ω) ∧
    ∃ (ν : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure ν),
      Cost (clip m) m ∧ IdentDistrib (X 0) (clip m) P ν ∧
      IdentDistrib (N X m) (done (clip m) m) P (iid ν) := by
  obtain ⟨_,h₀⟩ := hx.exists
  have hm := h₀.1.trans h₀.2
  have hm₀ := zero_le_one.trans hm
  have diag : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  obtain ⟨ν,hν,c,path,hx',_,hc,_⟩ :=
    pair_transfer mx mx (hi.comp (fun _ x => (x,x)) (fun _ => diag))
      (fun i => (hd i).comp diag) hx hm₀
  have mn := measurable_N mx hm₀
  have md := c.meas_done hm₀
  refine ⟨hm,mn,?_,ν,hν,c,hx',mn.aemeasurable,md.aemeasurable,?_⟩
  · filter_upwards [hc] with ω hw
    refine ⟨hw.2.1,?_,?_,hw.2.2⟩
    · rw [hw.1]
      exact one_lower c hm₀ le_rfl _
    · rw [hw.1]
      exact c.done_le _ hm₀
  · have he : N X m =ᵐ[P] done (clip m) m ∘ pairs X X :=
      hc.mono fun _ hw => hw.1
    rw [Measure.map_congr he,←Measure.map_map md path.measurable,path.map_eq]

end Realized
open Realized

/-- Lemma 6.1, equations (6.8)–(6.9), on any probability space. All
hypotheses concern only the cost sequence. Both strict positivities
follow from 1 ≤ X₁ ≤ m almost surely and E X₁ ≤ 2a. -/
theorem lemma61_realized (mx : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ m)
    (hl : a ≤ ∫ ω, X 0 ω ∂P) (hu : ∫ ω, X 0 ω ∂P ≤ 2*a) (hc : 0 < C) :
    P.real {ω | N X m ω < ⌊m/(C*a)⌋₊} ≤ 2/C ∧
    P.real {ω | ⌈C*m/a⌉₊ ≤ N X m ω} ≤ Real.exp (1-C*(1-Real.exp (-1))) := by
  obtain ⟨hm,_,_,ν,hν,c,hx',hn⟩ := count_transfer mx hi hd hx
  rw [hx'.integral_eq] at hl hu
  have h1 : 1 ≤ ∫ x, clip m x ∂ν := by
    simpa using integral_mono (integrable_const (μ := ν) (1 : ℝ)) (c.int ν) c.lo
  have ha : 0 < a := by linarith
  have eq (s : Set ℕ) : P.real {ω | N X m ω ∈ s} =
      (iid ν).real {w | done (clip m) m w ∈ s} :=
    congrArg ENNReal.toReal (hn.measure_mem_eq (Set.to_countable s).measurableSet)
  have f := lemma61 ν c (zero_lt_one.trans_le hm) ha hl hu hc
  exact ⟨(eq {k | k < ⌊m/(C*a)⌋₊}).trans_le f.1,
    (eq {k | ⌈C*m/a⌉₊ ≤ k}).trans_le f.2⟩

#print axioms lemma61_realized

end
end FirstBatch.V
