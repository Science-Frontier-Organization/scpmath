import FirstBatch.V.Groups
import FirstBatch.V.Band
import FirstBatch.V.Majority

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
abbrev Groups := ℕ → Path
abbrev grouped (P : Measure Case) [IsProbabilityMeasure P] : Measure Groups :=
  iid (iid (experiment P))

def finalBand (D : Cap) (B δ : ℝ) (v : Groups) :=
  if B < 4 * groups δ ∨ D = some 0 then full else
    let m := allowance B δ
    combine (groupIndex δ) (fun i => groupBand (horizon D m) m (v i))

def bound (D : Cap) (B δ : ℝ) (F : Measure ℕ) :=
  2662410 * rate (B/confidenceLog δ) F + mass D F

def succeeds (y r : ℝ) (b : Band) := covers b y ∧ length b ≤ r
def point (D : Cap) (B δ : ℝ) (v : Groups) := midpoint (finalBand D B δ v)

variable {D : Cap} {B δ : ℝ} (P : Measure Case) [IsProbabilityMeasure P]

theorem final_valid (D : Cap) (B δ : ℝ) (v : Groups) : valid (finalBand D B δ v) := by
  unfold finalBand
  split_ifs
  · exact ⟨le_rfl,zero_le_one,le_rfl⟩
  · exact valid_clip _ _

theorem final_meas (D : Cap) (B : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/10) :
    Measurable (finalBand D B δ) := by
  unfold finalBand
  by_cases s : B < 4 * groups δ ∨ D = some 0
  · simp only [if_pos s]
    exact measurable_const
  simp only [if_neg s]
  push_neg at s
  have g := (group_large (log_min hd hd') s.1).1
  have m := meas_group (horizon_pos s.2 g) (by linarith)
  let f (v : Groups) (i : ℕ) := groupBand (horizon D (allowance B δ)) (allowance B δ) (v i)
  exact clip_meas (meas_median (groupIndex δ) (f:=fun v i => (f v i).1)
    (fun i => (m.comp (measurable_pi_apply i)).fst))
    (meas_median (groupIndex δ) (f:=fun v i => (f v i).2)
    (fun i => (m.comp (measurable_pi_apply i)).snd))

theorem point_meas (D : Cap) (B : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/10) :
    Measurable (point D B δ) :=
  let m := final_meas D B hd hd'
  (m.fst.add m.snd).div_const _

theorem point_range (D : Cap) (B δ : ℝ) (v : Groups) :
    0 ≤ point D B δ v ∧ point D B δ v ≤ 1 := by
  have q := final_valid D B δ v
  unfold valid at q
  unfold point midpoint
  constructor <;> linarith

theorem full_bound (F : Measure ℕ) [IsProbabilityMeasure F]
    (hb : 0 < B) (p : 2 ≤ confidenceLog δ) (s : B < 4 * groups δ ∨ D = some 0) :
    1 ≤ bound D B δ F := by
  unfold bound
  rcases s with h|rfl
  · have q := small_budget F (by norm_num : (1:ℝ) ≤ 6)
      (div_pos hb (show 0 < confidenceLog δ by linarith)) (group_small p h)
    linarith [(mass_range F D).1]
  · rw [mass_zero]
    linarith [(rate_range F (B/confidenceLog δ)).1]

theorem length_bound (F : Measure ℕ) [IsProbabilityMeasure F] (D : Cap)
    (hb : 0 < B) (p : 2 ≤ confidenceLog δ) (h : 4 * groups δ ≤ B) :
    let m := allowance B δ
    let H := horizon D m
    mass (some H) F + 2 * (4 * (66560 * half H F / √m)) ≤ bound D B δ F := by
  intro m H
  have hm : 0 < m := by have := (group_large p h).1; unfold m; linarith
  have hh : 4 * (H:ℝ) ≤ m := horizon_bounds D hm.le
  have e := tail_compare F D hm
  have q := half_compare F hm (show (H:ℝ) ≤ m by linarith)
  have t := groups_rate F p hb h
  unfold bound
  rw [mul_div_assoc]
  change mass (some H) F ≤ _ at e
  change rate m F ≤ _ at t
  linarith

/-- Theorem 2.2. The length bound and coverage hold on the same event.
The rule itself takes no distribution as an argument. -/
theorem theorem22 (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hd' : δ ≤ 1/10) :
    1-δ ≤ (grouped P).real {v | succeeds (target P) (bound D B δ (marginal P))
      (finalBand D B δ v)} := by
  have p := log_min hd hd'
  by_cases s : B < 4 * groups δ ∨ D = some 0
  · have e (v : Groups) : succeeds (target P) (bound D B δ (marginal P))
        (finalBand D B δ v) := by
      rw [finalBand,if_pos s]
      exact ⟨target_range P,by simpa [length,full] using full_bound (marginal P) hb p s⟩
    simpa only [e,Set.setOf_true] using
      (show 1-δ ≤ (grouped P).real Set.univ by simp; linarith)
  simp only [finalBand,if_neg s]
  push_neg at s
  let m := allowance B δ
  let H := horizon D m
  let F := marginal P
  let a := half H F
  let l := lowerMean (some H) P
  let u := mass (some H) F
  have g : 4 ≤ m := (group_large p s.1).1
  have hm : 0 < m := by linarith
  have h : 1 ≤ H := horizon_pos s.2 g
  have ha : 0 < a := zero_lt_one.trans_le (half_min F h)
  have r := interval P (some H)
  refine amplify (iid (experiment P)) hd (k:=groupIndex δ) (groups_lower δ)
    (meas_good h hm a l u) (lemma62 P h (horizon_bounds D hm.le)) ?_
  intro v G sub big ok
  have goodB (i : ℕ) (hi : i ∈ G) :=
    (group_tight (w:=v i) hm ha r.1 (mass_range F (some H)).1 r.2.2.2 (ok i hi)).1
  have b := combine_tight (b:=fun i => groupBand H m (v i)) sub big r.1 r.2.2.2
    (show 0 ≤ 4 * (66560*a/√m) by positivity) r.2.1 r.2.2.1 goodB
  exact ⟨b.1,b.2.trans (length_bound F D hb p s.1)⟩

theorem hp_upper (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hd' : δ ≤ 1/10) :
    1-δ ≤ (grouped P).real
      {v | |point D B δ v-target P| ≤ bound D B δ (marginal P)/2} := by
  refine (theorem22 P D hb hd hd').trans (measureReal_mono ?_)
  intro w hw
  exact (midpoint_bound hw.1).trans (div_le_div_of_nonneg_right hw.2 (by norm_num))

#print axioms theorem22
#print axioms hp_upper

end
end FirstBatch.V
