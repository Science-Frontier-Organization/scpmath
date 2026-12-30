import FirstBatch.IV.ClockSampling
import FirstBatch.IV.CLTPoissonWeakJ1
import FirstBatch.IV.CLTPoissonMeasurable
import FirstBatch.IV.BorelLimit

/-! # The actual Poisson process at the step clock, equation (6.4) -/

open MeasureTheory Filter Topology

namespace FirstBatch.IV.Poisson

noncomputable section
open ClockGrid

variable {b n : ℕ} {μ v t : ℝ} {k : ℕ → ℝ}
  {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {P : Measure Ω} {Q : Measure Γ} {A : ℕ → Ω → Cloud} {B : Γ → Trajectory}

def clockVector (A : ℕ → Ω → Cloud) (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ) (n : ℕ)
    (ω : Ω) : Grid.Vector (n+1) := fun i =>
  k n * ((F A ω (clock b (i.val+1)) - μ*clock b (i.val+1)) /
     Real.sqrt (v * clock b (n+1)))

def clockRead (A : ℕ → Ω → Cloud) (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ) (n : ℕ)
    (ω : Ω) : Trajectory :=
  sampleStep n (clockVector A μ v b k n ω)

omit [MeasurableSpace Ω] in
lemma clockRead_eq (A : ℕ → Ω → Cloud) (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ)
    (n : ℕ) (ω : Ω) (ht : t ∈ Grid.interval) :
    clockRead A μ v b k n ω t =
      k n * ((F A ω (clock b (⌊(n:ℝ)*t⌋₊+1)) - μ*clock b (⌊(n:ℝ)*t⌋₊+1)) /
        Real.sqrt (v * clock b (n+1))) := by
  simp only [clockRead,sampleStep,Grid.meshTime,clockVector,min_eq_left (div_floor_le n ht)]

omit [MeasurableSpace Ω] in
lemma clockRead_change (A : ℕ → Ω → Cloud) (μ v : ℝ) (hb : 0 < b) (k : ℕ → ℝ)
    (n : ℕ) (ω : Ω) (ht : t ∈ Grid.interval) :
    clockRead A μ v b k n ω t = k n * Y A μ v (clock b (n+1)) ω (sn n t) := by
  rw [clockRead_eq _ _ _ _ _ _ _ ht,Y,← equation61 hb,
    mul_div_cancel₀ _ (clock_pos hb (Nat.succ_pos _)).ne']

lemma Process.clockVector_measurable (h : Process P A volume)
    (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (clockVector A μ v b k n) P :=
  aemeasurable_pi_lambda _ fun i =>
    (((h.F_coord (clock b (i.val+1))).sub_const _).div_const _).const_mul _

lemma Process.clockRead_coord (h : Process P A volume)
    (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    AEMeasurable (fun ω => clockRead A μ v b k n ω t) P :=
  (measurable_pi_apply (⟨min (Grid.meshTime n t) n,
    Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1))).comp_aemeasurable
      (h.clockVector_measurable μ v b k n)

lemma sampleStep_open (n : ℕ) {E : Set Trajectory} (he : UniformOpen Grid.interval E) :
    IsOpen ((sampleStep n) ⁻¹' E) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨δ,hδ,hx⟩ := he _ hx
  refine ⟨δ,hδ,fun y hy => hx _ (fun t _ => ?_)⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist y x _).trans_lt (Metric.mem_ball.mp hy)

lemma Process.clockRead_event (h : Process P A volume)
    (μ v : ℝ) (b : ℕ) (k : ℕ → ℝ) (n : ℕ) {E : Set Trajectory}
    (he : UniformOpen Grid.interval E) :
    NullMeasurableSet ((clockRead A μ v b k n) ⁻¹' E) P :=
  (h.clockVector_measurable μ v b k n).nullMeasurableSet_preimage
    (sampleStep_open n he).measurableSet

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Process.clock_limit (h : Process P A volume) (g : Grid.Absolute μ v)
    (hB : StandardBrownian Q B 1) (hb : 0 < b) (hk : Tendsto k atTop (𝓝 1)) :
    PathLimit Grid.interval atTop (fun _ : ℕ => P) (clockRead A μ v b k)
      Q (fun ω => sqrtLimit (B ω)) := by
  have hh : Tendsto (fun n : ℕ => clock b (n+1)) atTop atTop :=
    (travel_tendsto hb).comp (tendsto_add_atTop_nat 1)
  have hu := (h.path_limit g hB).reindex hh
  apply hu.transfer_all
  filter_upwards [hB.paths] with ω hω
  intro ε hε
  have hs : Set.MapsTo Real.sqrt Grid.interval Grid.interval := fun t ht =>
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht.2⟩⟩
  obtain ⟨δ,hδ,hd⟩ := time_change_local hω hk sn_limit hs (Eventually.of_forall sn_mem) hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd] with n hn z hz t ht
  rw [clockRead_change _ _ _ hb _ _ _ ht]
  simpa only [sqrtLimit,one_mul] using hn _ hz t ht

theorem Process.clock_weak (h : Process P A volume) (g : Grid.Absolute μ v)
    (hB : StandardBrownian Q B 1) (hb : 0 < b) (hk : Tendsto k atTop (𝓝 1)) :
    Tendsto (fun n => dLaw (X := clockRead A μ v b k n) P
      (toD_aemeasurable (ae_of_all _ (fun _ => sampleStep_cadlag n _))
        (fun t _ => h.clockRead_coord μ v b k n t)))
      atTop (𝓝 (sqrtPathLaw hB)) := by
  have hc (n : ℕ) : ∀ᵐ ω ∂P, CadlagOnUnit (clockRead A μ v b k n ω) :=
    ae_of_all P fun _ => sampleStep_cadlag n _
  have hj := Grid.path_to_j1 (h.clock_limit g hB hb hk) (Eventually.of_forall hc) hB.sqrt_paths
  exact weak_J1 hj hc (fun n t _ => h.clockRead_coord μ v b k n t) (fun t ht => (hB.sqrt_coord t ht).aemeasurable)

end
end FirstBatch.IV.Poisson
