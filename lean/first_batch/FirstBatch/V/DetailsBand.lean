import FirstBatch.V.ReviewGroups

/-! # The simultaneous bound before the rate comparison in §6.5 -/

namespace FirstBatch.V
open MeasureTheory Real Finset
open scoped Classical
noncomputable section

/-- (6.24)–(6.25) at the two raw medians, before clipping, and the same
coverage and length bound for the actual clipped output. -/
theorem eq625_raw {k : ℕ} {G : Finset ℕ} {b : ℕ → Band} {l u a m μ : ℝ}
    (hs : G ⊆ range (2*k+1)) (hg : k < G.card)
    (hl : 0 ≤ l) (hu : l+u ≤ 1) (ha : 0 ≤ a)
    (hμ : μ ∈ Set.Icc l (l+u))
    (h : ∀ i ∈ G, tight l u (4 * (66560*a/√m)) (b i)) :
    let L := median k (fun i => (b i).1)
    let U := median k (fun i => (b i).2)
    (l - 4 * (66560*a/√m) ≤ L ∧ L ≤ l) ∧
    (l+u ≤ U ∧ U ≤ l+u + 4 * (66560*a/√m)) ∧
    (μ ∈ Set.Icc l (l+u) ∧ Set.Icc l (l+u) ⊆ Set.Icc L U ∧ U-L ≤ u + 8*66560*a/√m) ∧
    includes l u (u + 8*66560*a/√m) (combine k b) := by
  intro L U
  have he : 0 ≤ 4 * (66560*a/√m) := by positivity
  have lu := hμ.1.trans hμ.2
  have lo := middle (f := fun i => (b i).1) hs hg (L := l-4*(66560*a/√m))
    (by linarith) (fun i hi => (h i hi).1)
  have hi := middle (f := fun i => (b i).2) hs hg hu (fun i hi => (h i hi).2)
  have w : U-L ≤ u + 8*66560*a/√m := by
    calc
      U-L ≤ (l+u + 4*(66560*a/√m)) - (l-4*(66560*a/√m)) := sub_le_sub hi.2 lo.1
      _ = _ := by ring
  have c := clip_full hl hu lo.2 lu hi.1
  refine ⟨lo,hi,⟨hμ,Set.Icc_subset_Icc lo.2 hi.1,w⟩,c.2.1,c.2.2,?_⟩
  change length (clip L U) ≤ _
  unfold length
  rw [c.1]
  exact (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans w

variable {B δ : ℝ}

/-- (6.25) for the actual data stream, retaining the identification
interval and the original constant C₀ = 66560 on one event. If the small
budget branch is used then H=0 and u=1, so the full interval suffices. -/
theorem eq625_original (P : Measure Case) [IsProbabilityMeasure P] (D : Cap)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    let m := allowance B δ
    let H := horizon D m
    let l := lowerMean (some H) P
    let u := mass (some H) (marginal P)
    let a := half H (marginal P)
    1-δ ≤ (dataLaw P).real {w | let I := reportedBand D B δ w
      target P ∈ Set.Icc l (l+u) ∧ Set.Icc l (l+u) ⊆ Set.Icc I.1 I.2 ∧
        length I ≤ u + 8*66560*a/√m} := by
  intro m H l u a
  have r := interval P (some H)
  have mu : target P ∈ Set.Icc l (l+u) := ⟨r.2.1,r.2.2.1⟩
  let C := u + 8*66560*a/√m
  let E := {v : Groups | includes l u C (finalBand D B δ v)}
  have g := final_meas D B hd hs
  have e : MeasurableSet E :=
    (measurableSet_le g.fst measurable_const).inter
      ((measurableSet_le measurable_const g.snd).inter
        (measurableSet_le (g.snd.sub g.fst) measurable_const))
  suffices q : 1-δ ≤ (grouped P).real E by
    refine (q.trans_eq (push_prob (grid_law (experiment P)) e).symm).trans
      (measureReal_mono ?_)
    intro w hw
    change includes l u C (reportedBand D B δ w) at hw
    exact ⟨mu,Set.Icc_subset_Icc hw.1 hw.2.1,hw.2.2⟩
  by_cases s : B < 4 * groups δ ∨ D = some 0
  · have z : H = 0 := by
      rcases s with h|h
      · have h4 : m < 4 := by
          have t := allowance_budget hb.le δ
          exact lt_of_mul_lt_mul_left (by rw [mul_comm 4] at h; exact t.trans_lt h)
            (groups_pos δ).le
        have t := horizon_bounds D (show 0 ≤ m by unfold m allowance; positivity)
        have h1 : (H:ℝ) < 1 := by change 4 * (H:ℝ) ≤ m at t; linarith
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast h1))
      · simp [H,h,horizon]
    have u1 : u = 1 := by rw [show u = mass (some H) (marginal P) from rfl,z,mass_zero]
    have ha : 0 ≤ a := integral_nonneg fun t => (billed_root H t).1
    have c : 1 ≤ C := by unfold C; rw [u1]; exact le_add_of_nonneg_right (by positivity)
    have all : E = Set.univ := by
      refine Set.eq_univ_of_forall fun v => ?_
      change includes l u C (finalBand D B δ v)
      rw [finalBand,if_pos s]
      exact ⟨r.1,r.2.2.2,by simpa [length,full] using c⟩
    rw [all]
    simp [hd.le]
  push_neg at s
  have m4 : 4 ≤ m := (group_large (log_min hd hs) s.1).1
  have hm : 0 < m := by linarith
  have h : 1 ≤ H := horizon_pos s.2 m4
  have ha : 0 < a := zero_lt_one.trans_le (half_min (marginal P) h)
  refine amplify (iid (experiment P)) hd (k := groupIndex δ) (groups_lower δ)
    (meas_good h hm a l u) (lemma62 P h (horizon_bounds D hm.le)) ?_
  intro v G sub big ok
  have goodB (i : ℕ) (hi : i ∈ G) :=
    (group_tight (w := v i) hm ha r.1 (mass_range (marginal P) (some H)).1
      r.2.2.2 (ok i hi)).1
  change includes l u C (finalBand D B δ v)
  rw [finalBand,if_neg (not_or.mpr ⟨not_lt.mpr s.1,s.2⟩)]
  exact (eq625_raw (b := fun i => groupBand H m (v i)) sub big r.1 r.2.2.2 ha.le mu
    goodB).2.2.2

#print axioms eq625_raw
#print axioms eq625_original

end
end FirstBatch.V
