import FirstBatch.V.Spending
import FirstBatch.V.Plan
import FirstBatch.V.Band

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable {H : ℕ} {m : ℝ} {w v : Path}

theorem done_known (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v)
    (q : ∀ i ≤ done (cost H) m w, matchAt w v i (offerFor H m w i)) :
    done (cost H) m v = done (cost H) m w := by
  let n := done (cost H) m w
  let k := patience H (w n).2
  let r := ⌊m - spent (cost H) n w⌋₊
  have a : spent (cost H) n w ≤ m := Cost.fits _ hm
  have b : spent (cost H) n v = spent (cost H) n w :=
    spent_known h e a (fun i hi => q i hi.le)
  have t : m < spent (cost H) (n+1) w := (cost_bounds h).over w m
  rw [spent_succ] at t
  have g : r < billed (time w n) k := by
    apply lt_of_not_ge
    intro le
    have z : cost H (w n) ≤ m - spent (cost H) n w :=
      (Nat.cast_le.mpr le).trans (Nat.floor_le (sub_nonneg.mpr a))
    linarith
  have hr := g.trans_le (billed_le _ _)
  have z := q n le_rfl
  have off : offerFor H m w n = r := min_eq_right hr.le
  rw [off,matchAt] at z
  have gv : r < billed (time v n) k :=
    (overrun_known (v n).1 k r hr).mpr (by
      rw [z]
      exact (overrun_known (w n).1 k r hr).mp g)
  apply ((cost_bounds h).done_eq v hm n).mpr
  refine ⟨b.le.trans a,?_⟩
  rw [spent_succ,b]
  have u : m - spent (cost H) n w < cost H (v n) := by
    rw [cost,e n]
    have d : (r:ℝ)+1 ≤ (billed (time v n) k:ℝ) := by exact_mod_cast show r+1 ≤ _ from gv
    exact (Nat.lt_floor_add_one _).trans_le d
  linarith

theorem offer_causal (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v) (i : ℕ)
    (q : ∀ j < i, matchAt w v j (offerFor H m w j)) :
    offerFor H m v i = offerFor H m w i := by
  by_cases a : spent (cost H) i w ≤ m
  · simp only [offerFor,e i,spent_known h e a q]
  have l : done (cost H) m w < i :=
    lt_of_not_ge (fun g => a (((cost_bounds h).done_ge w hm i).mp g))
  have g := done_known h hm e (fun j hj => q j (hj.trans_lt l))
  have b : m < spent (cost H) i v := by
    rw [←not_le,←(cost_bounds h).done_ge v hm i,g]
    exact not_le.mpr l
  rw [offer_out b.le,offer_out (le_of_not_ge a)]

theorem inputs_known (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v)
    (q : ∀ i, matchAt w v i (offerFor H m w i)) :
    done (cost H) m v = done (cost H) m w ∧ raw H m v = raw H m w ∧ rawJ H m v = rawJ H m w := by
  have a := done_known h hm e (fun j _ => q j)
  have t {i : ℕ} (hi : i < done (cost H) m w) :=
    challenge h e (Cost.fits (X:=cost H) w hm) (fun j _ => q j) hi
  refine ⟨a,?_,?_⟩
  · unfold raw stopped avg
    rw [a]
    exact congrArg (fun z : ℝ => z / (done (cost H) m w:ℝ))
      (sum_congr rfl (fun _ g => (t (mem_range.mp g)).2.1))
  · unfold rawJ stopped avg
    rw [a]
    exact congrArg (fun z : ℝ => z / (done (cost H) m w:ℝ))
      (sum_congr rfl (fun _ g => (t (mem_range.mp g)).2.2))

theorem band_known (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v)
    (q : ∀ i, matchAt w v i (offerFor H m w i)) : groupBand H m v = groupBand H m w := by
  obtain ⟨a,b,c⟩ := inputs_known h hm e q
  simp only [groupBand,a,b,c]

def rmsPlan (D : Cap) {B : ℝ} (hb : 0 < B) : Plan D B (estimate D B) := by
  by_cases s : B < 4 ∨ D = some 0
  · rw [show estimate D B = fun _ => 1/2 from funext (fun _ => if_pos s)]
    exact Plan.constant D hb.le _
  have neg := s
  push_neg at s
  have h := horizon_pos s.2 s.1
  exact {
    offer := offerFor (horizon D B) B
    meas := meas_offerFor _ _
    output := estimate_meas _ _
    finite := ⟨_,offer_finite h B⟩
    cap := offer_cap D B
    budget := paid_total _ hb.le
    causal := fun _ _ i e q => offer_causal h hb.le e i q
    readout := fun w v e q => by
      simp only [estimate,if_neg neg,(inputs_known h hb.le e q).2.1]
  }

#print axioms rmsPlan

end
end FirstBatch.V
