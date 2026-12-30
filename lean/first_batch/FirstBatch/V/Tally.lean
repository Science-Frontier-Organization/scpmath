import FirstBatch.V.Chain

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Topology
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}
namespace Selection
variable (s : Selection d)

def tally (f : α → ℝ) (w : ℕ → α) :=
  if h : (s.seen w).Finite then ∑ i ∈ h.toFinset, f (w i) else 0

theorem tally_agrees (f : α → ℝ) {n : ℕ} {w : ℕ → α} (e : w ∈ s.covered n) :
    s.sum f n w = s.tally f w := by
  have h := (range n).finite_toSet.subset (show s.seen w ⊆ _ from e)
  rw [tally,dif_pos h]
  exact s.on_cell (n:=n) ((Set.Finite.toFinset_subset (hs:=h)).mpr e) h.coe_toFinset.symm f

theorem eventually_covered {w : ℕ → α} (h : (s.seen w).Finite) :
    ∀ᶠ n in atTop, w ∈ s.covered n := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range h.toFinset
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (Set.Finite.toFinset_subset (hs:=h)).mp (hN.trans (range_mono hn))

theorem tally_bound {f : α → ℝ} {C r : ℝ} (h : ∀ x, |f x| ≤ C) {w : ℕ → α}
    (m : (s.seen w).Finite) (a : ∀ n, (s.count n w:ℝ) ≤ r) :
    |s.tally f w| ≤ r*|C| := by
  obtain ⟨n,hn⟩ := (s.eventually_covered m).exists
  rw [←s.tally_agrees f hn]
  exact (s.sum_bound (fun x => (h x).trans (le_abs_self C)) _ _).trans
    (mul_le_mul_of_nonneg_right (a n) (abs_nonneg _))

theorem tally_mono {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) {w : ℕ → α}
    (m : (s.seen w).Finite) : s.sum f n w ≤ s.tally f w := by
  rw [s.sum_eq,tally,dif_pos m]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hi => m.mem_toFinset.mpr (mem_filter.mp hi).2) (fun _ _ _ => h _)

theorem tally_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (w) : 0 ≤ s.tally f w := by
  unfold tally
  split_ifs
  · exact sum_nonneg (fun _ _ => h _)
  · exact le_rfl

variable [IsProbabilityMeasure μ]

theorem tally_convergence (hs : s.Stops) {f : α → ℝ} (t : Test f) :
    Integrable (s.tally f) (iid μ) ∧
    Tendsto (fun n => ∫ w, s.sum f n w ∂iid μ) atTop (𝓝 (∫ w, s.tally f w ∂iid μ)) := by
  obtain ⟨T,b,e⟩ := hs
  obtain ⟨C,c⟩ := t.bound
  have a n := (s.test_sum t n).meas.aestronglyMeasurable (μ:=iid μ)
  have lim : ∀ᵐ w ∂iid μ, Tendsto (fun n => s.sum f n w) atTop (𝓝 (s.tally f w)) := by
    filter_upwards [e] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [s.eventually_covered hw.1] with n hn
    exact (s.tally_agrees f hn).symm
  constructor
  · refine (b.mul_const |C|).mono' (aestronglyMeasurable_of_tendsto_ae _ a lim) ?_
    filter_upwards [e] with w hw
    exact (Real.norm_eq_abs _).le.trans (s.tally_bound c hw.1 hw.2)
  · refine tendsto_integral_of_dominated_convergence (fun w => T w * |C|) a
      (b.mul_const _) ?_ lim
    intro n
    filter_upwards [e] with w hw
    rw [Real.norm_eq_abs]
    exact (s.sum_bound (fun x => (c x).trans (le_abs_self C)) n w).trans
      (mul_le_mul_of_nonneg_right (hw.2 _) (abs_nonneg _))

theorem tally_center (hs : s.Stops) :
    (∫ w, s.tally d.L w ∂iid μ) = ∫ w, s.tally d.K w ∂iid μ :=
  tendsto_nhds_unique ((s.tally_convergence hs d.testL).2.congr
    (fun n => s.sum_center n)) (s.tally_convergence hs d.testK).2

theorem charge_bound (hs : s.Stops) (hk : ∀ x, 0 ≤ d.K x) (n : ℕ) :
    (∫ w, s.sum d.K n w ∂iid μ) ≤ ∫ w, s.tally d.K w ∂iid μ := by
  have i := (s.tally_convergence hs d.testK).1
  obtain ⟨_,_,e⟩ := hs
  exact integral_mono_ae ((s.test_sum d.testK n).int _) i
    (e.mono fun _ hw => s.tally_mono hk n hw.1)

end Selection

end
end FirstBatch.V
