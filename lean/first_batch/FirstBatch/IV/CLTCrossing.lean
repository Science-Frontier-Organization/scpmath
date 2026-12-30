import FirstBatch.IV.CLTOscillation

/-! # IV §4.2. Restoring the crossing terms for all increments simultaneously -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {μ v ε : ℝ} {M n d : ℕ} {s t : Vector d}

def cuts (M n : ℕ) (s t : Vector d) (S : Config) :=
  ∑ i, lost M (meshTime n (s i)) (meshTime n (t i)) S

lemma cuts_nonneg (M n : ℕ) (s t : Vector d) (S : Config) : 0 ≤ cuts M n s t S :=
  sum_nonneg fun _ _ => lost_nonneg ..

lemma avg_cuts (hM : 0 < M) (n : ℕ) (hs : Inside s t) :
    (law M n).avg (cuts M n s t) ≤ d*129 := by
  unfold cuts
  rw [FiniteLaw.avg_sum _ univ (fun i => lost M (meshTime n (s i)) (meshTime n (t i)))]
  refine (sum_le_sum (s := univ) fun i _ =>
    lost_avg hM (meshTime n (s i)) (mesh_le n (hs i).2.2)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma cuts_identity (μ v : ℝ) (M n : ℕ) (hs : Inside s t) (S : Config) :
    (∑ i, |diffVec s t (unitPath μ v M n S) i - pieces μ v M n s t S i|) =
      cuts M n s t S / Real.sqrt (v*n) := by
  unfold cuts
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  have e := mesh_mono n (hs i).2.1.le
  unfold diffVec pieces isolated scaled
  rw [unitPath_eq,unitPath_eq,← sub_div,prefix_split e,← sub_div,add_sub_cancel_left,
    abs_of_nonneg (div_nonneg (lost_nonneg ..) (Real.sqrt_nonneg _))]

lemma cuts_bad (hv : 0 < v) (hM : 0 < M) (hn : 0 < n) (hs : Inside s t) (he : 0 < ε) :
    (law M n).toMeasure.real {S | ε * Real.sqrt (v*n) ≤ cuts M n s t S} ≤
      d*129/(ε*Real.sqrt v)/Real.sqrt n := by
  rw [FiniteLaw.toMeasure_real]
  refine ((law M n).markov (cuts M n s t) (fun S _ => cuts_nonneg ..)
    (show 0 < ε * Real.sqrt (v*n) by positivity)).trans ?_
  rw [Real.sqrt_mul hv.le,← mul_assoc ε,div_div]
  exact div_le_div_of_nonneg_right (avg_cuts hM n hs) (by positivity)

def meshSteps (μ v : ℝ) (M n d : ℕ) (S : Config) :=
  steps (pieces μ v M n (leftTime d) (rightTime d) S)

lemma sampled_error (μ : ℝ) (hv : 0 < v) (hM : 0 < M) (hn : 0 < n) (d : ℕ) (he : 0 < ε) :
    (law M n).toMeasure.real {S | ¬ NearOn interval
      (sampled d (unitPath μ v M n S)) (meshSteps μ v M n d S) ε} ≤
      d*129/(ε*Real.sqrt v)/Real.sqrt n := by
  refine le_trans ?_ (cuts_bad hv hM hn (uniform_inside d) he)
  refine measureReal_mono ?_
  intro S hS
  by_contra hno
  have hz : cuts M n (leftTime d) (rightTime d) S / Real.sqrt (v*n) < ε :=
    (div_lt_iff₀ (by positivity)).mpr (lt_of_not_ge hno)
  rw [← cuts_identity μ v M n (uniform_inside d)] at hz
  exact hS fun t _ => (steps_bound _ _ t).trans_lt hz

/-- Uniform approximation of the integer-time process by d isolated
increments. The second term vanishes with n for every fixed d. -/
theorem coarse_error (h : Absolute μ v) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M n d : ℕ, 0 < M → n^3 ≤ M → 0 < d → d ≤ n →
      (law M n).toMeasure.real {S | ¬ NearOn interval
        (unitPath μ v M n S) (meshSteps μ v M n d S) ε} ≤
      C/d + d*129/(ε/2*Real.sqrt v)/Real.sqrt n := by
  obtain ⟨C,hC,hc⟩ := oscillation h (half_pos he)
  refine ⟨C,hC,fun M n d hM hd hd' hn => ?_⟩
  have u := hc M n d hM hd hd' hn
  have w := sampled_error μ h.strict.2.2 hM (hd'.trans_le hn) d (half_pos he)
  refine le_trans ?_ (add_le_add u w)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro S hS
  by_cases hb : NearOn interval (unitPath μ v M n S) (sampled d (unitPath μ v M n S)) (ε/2)
  · right
    intro hw
    exact hS ((hb.trans hw).mono (by linarith))
  · exact Or.inl hb


end
end FirstBatch.IV.Grid
