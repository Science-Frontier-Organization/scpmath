import FirstBatch.V.ObservableReplay
import FirstBatch.V.BandPath

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Online
variable {D : Cap} {B δ : ℝ} {f : Path → ℝ} {β : Type*} [MeasurableSpace β]

def evaluate (r : Rule) (B : ℝ) (g : Path → β) (x : Tape) :=
  g (r.replay x ⌊B⌋₊).2

lemma evaluate_meas (r : Rule) (B : ℝ) {g : Path → β} (m : Measurable g) :
    Measurable (evaluate r B g) :=
  m.comp (r.replay_meas _).snd

omit [MeasurableSpace β] in
lemma evaluate_prefix (r : Rule) (g : Path → β) {x y : Tape} (e : x.1 = y.1)
    (h : ∀ i < ⌊B⌋₊, x.2 i = y.2 i) : evaluate r B g x = evaluate r B g y := by
  rw [evaluate,evaluate,r.replay_prefix e h]

omit [MeasurableSpace β] in
theorem evaluate_eq (p : Adaptive D B f) (g : Path → β)
    (s : ∀ w v, seeds w v → (∀ i, matchAt w v i (p.clock ⌊B⌋₊ w i)) → g v = g w)
    (w : Path) : evaluate (compile p) B g ((compile p).tape w) = g w := by
  rw [evaluate,Rule.replay_eq _ (legal p),Rule.frame,read_eq]
  exact s _ _ (view_records _ _).1 (view_records _ _).2

theorem estimate_tape (D : Cap) (hb : 0 < B) :
    ∃ r : Rule, r.Legal D ∧ Measurable (evaluate r B r.result) ∧
      ∀ w, evaluate r B r.result (r.tape w) = estimate D B w := by
  let r := compile (rmsPlan D hb).execute
  refine ⟨r,legal _,evaluate_meas _ _ r.meas_result,fun w => ?_⟩
  rw [evaluate,Rule.replay_eq _ (legal _),Rule.frame]
  exact congrFun (readout _) w

/-- A single finite transcript, read twice, gives both the interval
and its midpoint. The policy and both readers are common to every P. -/
theorem confidence_tape (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    ∃ r : Rule, r.Legal D ∧ Measurable (evaluate r B (reportedBand D B δ)) ∧
      Measurable (evaluate r B r.result) ∧
      (∀ w, evaluate r B (reportedBand D B δ) (r.tape w) = reportedBand D B δ w ∧
        evaluate r B r.result (r.tape w) = midpoint (reportedBand D B δ w)) ∧
      ∀ (P : Measure Case) [IsProbabilityMeasure P],
        1-δ ≤ (dataLaw P).real {w | succeeds (target P) (bound D B δ (marginal P))
          (evaluate r B (reportedBand D B δ) (r.tape w))} := by
  obtain ⟨m,_,p,s⟩ := executable_band D hb hd hs
  let r := compile p
  have a : ∀ w, evaluate r B (reportedBand D B δ) (r.tape w) = reportedBand D B δ w :=
    evaluate_eq p _ s
  refine ⟨r,legal p,evaluate_meas _ _ m,evaluate_meas _ _ r.meas_result,
    fun w => ⟨a w,?_⟩,fun P _ => ?_⟩
  · rw [evaluate,Rule.replay_eq _ (legal p),Rule.frame]
    exact congrFun (readout p) w
  · simp only [a]
    exact theorem22_path P D hb hd hs

#print axioms estimate_tape
#print axioms confidence_tape
end Online

end
end FirstBatch.V
