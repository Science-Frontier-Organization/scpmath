import FirstBatch.V.Purchase
import FirstBatch.V.Signals

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical
variable {D : Cap} {f : Path → ℝ} {B r δ : ℝ}

namespace Purchase
variable (p : Purchase D f) (F : Measure ℕ) [IsProbabilityMeasure F] (b : ℝ)

theorem signals_public (w v : Path)
    (hv : ∀ i, v i = w i ∨ v i = (signals F b).τ (w i)) : common w v := by
  intro i
  rcases hv i with e|e <;> rw [e] <;> exact ⟨rfl,rfl⟩

def selected : Selection (signals F b) where
  seen := p.seen
  meas := p.inspect
  stable w v h e := (p.stable w v (signals_public F b w v h) e).1

theorem selected_reads : (p.selected F b).Reads f :=
  fun w v h e => (p.stable w v (signals_public F b w v h) e).2

theorem count_le (w : Path) (n : ℕ) :
    ((p.selected F b).count n w : ℝ) ≤ p.fee n w := by
  let s := (range n).filter fun i => i ∈ p.seen w
  have q : (∑ _ ∈ s, (1:ℝ)) ≤ p.fee n w := by
    apply sum_le_sum
    intro i hi
    exact_mod_cast show (1:ℕ) ≤ time w i from (p.legal w i (mem_filter.mp hi).2).1
  simpa [s,Selection.count,selected] using q

theorem stops (h : p.Expected (positive F b) B) : (p.selected F b).Stops := by
  obtain ⟨T,i,_,a⟩ := h
  refine ⟨T,i,?_⟩
  filter_upwards [a] with w hw
  exact ⟨hw.1,fun n => (p.count_le F b w n).trans (hw.2 n)⟩

theorem path_charge (hb : 0 < b) (n : ℕ) (w : Path) :
    (p.selected F b).sum (signals F b).K n w ≤ p.fee n w / (64*b) := by
  rw [Selection.sum_eq,fee,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  exact cost_information F b hb _ (p.legal w i (mem_filter.mp hi).2).1

theorem charge (hb : 0 < b) (h : p.Expected (positive F b) B) (n : ℕ) :
    ∫ w, (p.selected F b).sum (signals F b).K n w ∂dataLaw (positive F b) ≤ B / (64*b) := by
  obtain ⟨T,i,g,a⟩ := h
  have e := ((p.selected F b).test_sum (signals F b).testK n).int (dataLaw (positive F b))
  refine (integral_mono_ae e (i.div_const (64*b)) ?_).trans ?_
  · filter_upwards [a] with w hw
    exact (p.path_charge F b hb n w).trans (div_le_div_of_nonneg_right (hw.2 n) (by positivity))
  · rw [integral_div]
    exact div_le_div_of_nonneg_right g (by positivity)

/-- (3.5) for all adaptive policies, with arbitrary prior knowledge of the
costs and an expected (not pathwise) budget. -/
theorem lemma32 (hb : 0 < b) (h : p.Expected (positive F b) B) :
    (p.selected F b).relEntropy ≤ B/(64*b) :=
  (p.selected F b).chain (p.stops F b h) (p.charge F b hb h)

variable {F}
theorem alt_hp (hb : 0 < b) (h : p.Expected (positive F b) B)
    (hd : 0 < δ) (hs : δ ≤ 1/10) (hc : B/(64*b) ≤ confidenceLog δ / 64)
    (hp : Accurate (dataLaw (positive F b)) (target (positive F b)) r δ f)
    (hn : Accurate (dataLaw (negative F b)) (target (negative F b)) r δ f) :
    rate b F / 32 ≤ r := by
  rw [positive_mean] at hp
  rw [negative_mean] at hn
  exact (p.selected F b).gap (p.stops F b h) (p.charge F b hb h) hd hs hc
    p.measurable (p.selected_reads F b) hp
    (within_push ((costProfile b).with_seed F) p.measurable hn)

theorem set_scale (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    0 < B/confidenceLog δ ∧ B/(64*(B/confidenceLog δ)) = confidenceLog δ/64 := by
  have e : 0 < confidenceLog δ := by linarith [log_min hd hs]
  exact ⟨by positivity,by field_simp; ring⟩

theorem proposition31 (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10)
    (h : p.Works F B) (hp : UniformHP F f r δ) :
    rate (B/confidenceLog δ) F / 32 ≤ r := by
  have e := set_scale hb hd hs
  have q := compatible_perturbations F (B/confidenceLog δ)
  exact p.alt_hp _ e.1 (h _ q.1.2) hd hs e.2.le (hp _ q.1.2) (hp _ q.2.2)

/-- The same two laws at scale B suffice here. Their information
budget is 1/64, which is even below log(10)/64. -/
theorem corollary31 (hb : 0 < B) (hr : 0 ≤ r)
    (h : p.Works F B) (hp : UniformRMS F f r) :
    rate B F / 32 ≤ √10 * r := by
  have q := compatible_perturbations F B
  have a := hp _ q.1.2
  have b' := hp _ q.2.2
  rw [positive_mean] at a
  rw [negative_mean] at b'
  have c : B/(64*B) ≤ confidenceLog (1/10) / 64 := by
    rw [show B/(64*B) = 1/64 by field_simp; ring]
    linarith [log_min (δ:=1/10) (by norm_num) le_rfl]
  have k := h _ q.1.2
  exact (p.selected F B).gap_rms (p.stops F B k) (p.charge F B hb k) c hr p.measurable
    (p.selected_reads F B) a (quadratic_push ((costProfile B).with_seed F) p.measurable b')
end Purchase

#print axioms Purchase.lemma32
#print axioms Purchase.proposition31
#print axioms Purchase.corollary31

end
end FirstBatch.V
