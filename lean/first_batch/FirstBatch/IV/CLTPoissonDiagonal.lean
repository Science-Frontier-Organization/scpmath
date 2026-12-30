import FirstBatch.IV.CLTUniform
import FirstBatch.IV.ContinuousModel

/-! # IV §4. A diagonal mesh for the full Poisson functional -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud}

/-- Almost-sure stabilization of measurable finite vectors implies convergence
of the probability of *any* mismatch. No measurability of the proposed limit is
needed, since the containing tail events use only the approximants. -/
lemma probability_of_mismatch {d : ℕ} (f : ℕ → Ω → Grid.Vector d) (g : Ω → Grid.Vector d)
    (hm : ∀ i, Measurable (f i))
    (he : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, f i ω = g ω) :
    Tendsto (fun i => P {ω | f i ω ≠ g ω}) atTop (𝓝 0) := by
  let E (n : ℕ) := {ω | ¬ ∀ i ≥ n, ∀ j ≥ n, f i ω = f j ω}
  have hE (n) : MeasurableSet (E n) := by
    have eq : E n = (⋂ i, ⋂ _ : i ≥ n, ⋂ j, ⋂ _ : j ≥ n,
        {ω | f i ω = f j ω})ᶜ := by ext ω; simp only [E,Set.mem_setOf,Set.mem_compl_iff,
          Set.mem_iInter]
    rw [eq]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (hm i) (hm j)).compl
  have hanti : Antitone E := by
    intro n m h ω hω e
    exact hω fun i hi j hj => e i (h.trans hi) j (h.trans hj)
  have hzero : P (⋂ i, E i) = 0 := by
    have h : ∀ᵐ ω ∂P, ω ∉ ⋂ i, E i := by
      filter_upwards [he] with ω hω
      obtain ⟨n,hn⟩ := eventually_atTop.mp hω
      exact fun h => Set.mem_iInter.mp h n fun i hi j hj => (hn i hi).trans (hn j hj).symm
    simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp h
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun i => (hE i).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  rw [hzero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with i
  refine measure_mono_ae ?_
  filter_upwards [he] with ω hω hne hall
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop i).and hω).exists
  exact hne ((hall i le_rfl j hj).trans hj')

def profile (M n : ℕ) (S : Config) : Grid.Vector (n+1) := fun i => pre M i.val S

def genuine (A : ℕ → Ω → Cloud) (n : ℕ) (ω : Ω) : Grid.Vector (n+1) :=
  fun i => F A ω i.val

def mismatch (A : ℕ → Ω → Cloud) (M n : ℕ) :=
  {ω | profile M n (raster M n (A n ω)) ≠ genuine A n ω}

/-- The choice of one mesh per integer horizon is deterministic. Each mesh
matches *all* prefixes simultaneously with probability at least 1−1/(n+1). -/
theorem diagonal_mesh
    (hr : ∀ M : ℕ, 0 < M → ∀ n : ℕ, Measurable (fun ω => raster M n (A n ω)))
    (he : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ∀ k ≤ n,
      Grid.F (raster M n (A n ω) ∩ Grid.window 0 (k*M)) = F A ω k) :
    ∃ M : ℕ → ℕ, (∀ n, 0 < M n) ∧ (∀ n, n^3 ≤ M n) ∧
      (∀ n, P (mismatch A (M n) n) ≤ ENNReal.ofReal (1/((n:ℝ)+1))) ∧
      Tendsto (fun n => P (mismatch A (M n) n)) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ m : ℕ, 0 < m ∧ n^3 ≤ m ∧
      P (mismatch A m n) ≤ ENNReal.ofReal (1/((n:ℝ)+1)) := by
    let f := fun j ω => profile (j+1) n (raster (j+1) n (A n ω))
    have hm (j : ℕ) : Measurable (f j) := by
      have hp : Measurable (profile (j+1) n) := fun _ _ => MeasurableSpace.measurableSet_top
      exact hp.comp (hr _ (Nat.succ_pos _) n)
    have ha : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, f i ω = genuine A n ω := by
      filter_upwards [he n] with ω hω
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with i hi
      exact funext fun k => hi k.val (Nat.le_of_lt_succ k.isLt)
    have hz := probability_of_mismatch f (genuine A n) hm ha
    have ht : (0:ℝ≥0∞) < ENNReal.ofReal (1/((n:ℝ)+1)) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop (n^3)).and (hz.eventually (gt_mem_nhds ht))).exists
    exact ⟨j+1,Nat.succ_pos _,by omega,hj'.le⟩
  choose M hm hd hb using h
  refine ⟨M,hm,hd,hb,?_⟩
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hb)


end
end FirstBatch.IV.Poisson
