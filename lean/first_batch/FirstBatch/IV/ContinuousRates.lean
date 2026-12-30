import FirstBatch.IV.RealWindow

/-! # The mean and variance rates in the homogeneous Poisson model -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {N M n : ℕ} {t μ v : ℝ}

lemma floor_upper (t : ℝ) : t ≤ ((⌊t⌋₊+1:ℕ):ℝ) := by
  rw [Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

theorem Process.mean_estimate (h : Process P A volume) (g : Grid.Absolute μ v) (ht : 0 ≤ t) :
    |m P A t - μ*t| ≤ 584 := by
  apply le_of_tendsto (((h.part_mean_limit (floor_upper t)).sub_const (μ*t)).abs)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((⌊t⌋₊+1)^3)] with M hM hf
  exact part_mean_estimate g hM hf (Nat.floor_le ht) (Nat.lt_floor_add_one _).le

theorem Process.variance_estimate (h : Process P A volume) (g : Grid.Absolute μ v)
    (ht : 1 ≤ t) : |V P A t - v*t| ≤ 2200000 * Real.sqrt t := by
  apply le_of_tendsto (((h.part_var_limit (floor_upper t)).sub_const (v*t)).abs)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((⌊t⌋₊+1)^3)] with M hM hf
  exact part_var_estimate g hM hf (Nat.floor_le (zero_le_one.trans ht)) (Nat.lt_floor_add_one _).le ht

theorem Process.mean_rate (h : Process P A volume) (g : Grid.Absolute μ v) :
    Tendsto (fun t => m P A t / t) atTop (𝓝 μ) := by
  have hu : Tendsto (fun t : ℝ => 584 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually (gt_mem_nhds hε)] with t ht he
  rw [Real.dist_eq,div_sub' ht.ne',mul_comm t,abs_div,abs_of_pos ht]
  exact (div_le_div_of_nonneg_right (h.mean_estimate g ht.le) ht.le).trans_lt he

theorem Process.variance_rate (h : Process P A volume) (g : Grid.Absolute μ v) :
    Tendsto (fun t => V P A t / t) atTop (𝓝 v) := by
  have hu : Tendsto (fun t : ℝ => 2200000 / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_tends_infty
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ),hu.eventually (gt_mem_nhds hε)] with t ht he
  have ht' := zero_lt_one.trans_le ht
  rw [Real.dist_eq,div_sub' ht'.ne',mul_comm t,abs_div,abs_of_pos ht']
  refine (div_le_div_of_nonneg_right (h.variance_estimate g ht) ht'.le).trans_lt ?_
  have hp := Real.sqrt_pos.mpr ht'
  have hs := Real.sq_sqrt ht'.le
  rw [div_lt_iff₀ ht']
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp he) hp
  rw [mul_assoc,← sq,hs] at hh
  exact hh

/-- The rates used in the proof agree with the continuous definitions for
every realization of the simple Poisson process. -/
def Rates (P : Measure Ω) (A : ℕ → Ω → Cloud) (μ v : ℝ) :=
  Tendsto (fun t => m P A t / t) atTop (𝓝 μ) ∧
  Tendsto (fun t => V P A t / t) atTop (𝓝 v)

theorem Process.rates (h : Process P A volume) (g : Grid.Absolute μ v) :
    Rates P A μ v := ⟨h.mean_rate g,h.variance_rate g⟩

omit [IsProbabilityMeasure P] in
lemma Rates.unique {a d : ℝ} (h : Rates P A μ v) (g : Rates P A a d) : μ = a ∧ v = d :=
  ⟨tendsto_nhds_unique h.1 g.1,tendsto_nhds_unique h.2 g.2⟩

theorem Process.rates_iff (h : Process P A volume) :
    Rates P A μ v ↔ Grid.Absolute μ v := by
  refine ⟨fun r => ?_,h.rates⟩
  obtain ⟨a,d,hg,_⟩ := Grid.absolute_rates
  obtain ⟨rfl,rfl⟩ := r.unique (h.rates hg)
  exact hg

/-- Strict inequalities of Lemma 3.3 for the constants defined by the
continuous Poisson model. -/
theorem Process.lemma33 (h : Process P A volume) (r : Rates P A μ v) :
    0 < μ ∧ μ < 1 ∧ 0 < v :=
  (h.rates_iff.mp r).strict

end
end FirstBatch.IV.Poisson
