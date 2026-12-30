import FirstBatch.IV.RasterLimit
import FirstBatch.IV.Occupancy
import FirstBatch.IV.CutMoment

/-! # IV §3.2. The three windows of a fixed cut

The logarithmic counts for all three windows stabilize simultaneously on
the same sequence of random rasters. The finite cut estimate applies to
the smaller raster window by exact restriction of the occupation law. -/

namespace FirstBatch.IV.Poisson
open MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*}

/-- Equation (3.4) for the continuous point configuration. -/
def defect (A : ℕ → Ω → Cloud) (ω : Ω) (s u t : ℝ) :=
  logZ A ω s t - logZ A ω s u - logZ A ω u t

namespace Cut

def value (M : ℕ) (s u t : ℝ) (S : Grid.Config) :=
  cutDefect Grid.arc (S ∩ Grid.window (atCell M s) (atCell M t)) (2*atCell M u)

def atMesh (A : ℕ → Ω → Cloud) (s u t : ℝ) (n : ℕ) (ω : Ω) :=
  value (n+1) s u t (raster (n+1) ⌈t⌉₊ (A ⌈t⌉₊ ω))

variable {s u t : ℝ}

lemma value_eq (hs : s ≤ u) (ht : u ≤ t) (M : ℕ) (S : Grid.Config) :
    value M s u t S =
      Grid.F (S ∩ Grid.window (atCell M s) (atCell M t)) -
      Grid.F (S ∩ Grid.window (atCell M s) (atCell M u)) -
      Grid.F (S ∩ Grid.window (atCell M u) (atCell M t)) := by
  rw [value,Grid.defect_eq inter_subset_right,inter_assoc,inter_assoc,
    inter_eq_right.mpr (Grid.window_mono le_rfl (cell_mono _ ht)),
    inter_eq_right.mpr (Grid.window_mono (cell_mono _ hs) le_rfl)]

lemma value_measurable (M : ℕ) (s u t : ℝ) : Measurable (value M s u t) :=
  fun _ _ => MeasurableSpace.measurableSet_top

lemma value_nonneg (M : ℕ) (s u t : ℝ) (S : Grid.Config) : 0 ≤ value M s u t S :=
  cutDefect_nonneg _ _ _

variable [MeasurableSpace Ω] {P : Measure Ω} {ρ : Measure Plane} {A : ℕ → Ω → Cloud}

lemma atMesh_measurable (h : Process P A ρ) (s u t : ℝ) (n : ℕ) :
    Measurable (atMesh A s u t n) :=
  (value_measurable _ _ _ _).comp (h.raster_measurable (Nat.succ_pos n) _)

lemma eventual (h : Process P A ρ) (hs : s ≤ u) (ht : u ≤ t) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, atMesh A s u t n ω = defect A ω s u t := by
  filter_upwards [h.raster_window (Nat.le_ceil t) s,
    h.raster_window (ht.trans (Nat.le_ceil t)) s,h.raster_window (Nat.le_ceil t) u]
    with ω hst hsu hut
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hst,
    (tendsto_add_atTop_nat 1).eventually hsu,(tendsto_add_atTop_nat 1).eventually hut]
    with n h₁ h₂ h₃
  rw [atMesh,value_eq hs ht,defect,h₁,h₂,h₃]

lemma mesh_exp [IsProbabilityMeasure P] (h : Process P A ρ) (hr : Intensity ρ)
    (s u t : ℝ) (n : ℕ) :
    Integrable (fun ω => Real.exp (atMesh A s u t n ω)) P ∧
    (∫ ω, Real.exp (atMesh A s u t n ω) ∂P) ≤ 129 := by
  let M := n+1
  let N := ⌈t⌉₊
  let X := fun ω => raster M N (A N ω)
  let f := fun S => Real.exp (value M s u t S)
  have hm : Measurable X := h.raster_measurable (Nat.succ_pos n) N
  have mf : Measurable f := (value_measurable M s u t).exp
  obtain ⟨p,hp,he⟩ := h.raster_density hr (Nat.succ_pos n) N
  change P.map X = (bits p (Grid.window 0 (N*M))).toMeasure at he
  have hw : Grid.window (atCell M s) (atCell M t) ⊆ Grid.window 0 (N*M) :=
    Grid.window_mono (Nat.zero_le _) ((cell_mono M (Nat.le_ceil t)).trans_eq (cell_nat _ _))
  constructor
  · apply (integrable_map_measure mf.aestronglyMeasurable hm.aemeasurable).mp
    rw [he]
    exact FiniteLaw.integrable _ _
  · change (∫ ω, f (X ω) ∂P) ≤ 129
    rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable,he,FiniteLaw.integral_eq]
    exact (avg_bits_restrict p hw (fun S => Real.exp (cutDefect Grid.arc S
      (2*atCell M u)))).le.trans (Grid.exp_defect hp _ _ _)

end Cut

variable [MeasurableSpace Ω] {P : Measure Ω} {ρ : Measure Plane} {A : ℕ → Ω → Cloud}
  {s u t : ℝ}

lemma Process.defect_measurable (h : Process P A ρ) (hs : s ≤ u) (ht : u ≤ t) :
    AEMeasurable (fun ω => defect A ω s u t) P := by
  apply aemeasurable_of_tendsto_metrizable_ae (f := Cut.atMesh A s u t)
    atTop (fun n => (Cut.atMesh_measurable h s u t n).aemeasurable)
  filter_upwards [Cut.eventual h hs ht] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ he => he.symm)

lemma Process.defect_nonneg (h : Process P A ρ) (hs : s ≤ u) (ht : u ≤ t) :
    ∀ᵐ ω ∂P, 0 ≤ defect A ω s u t := by
  filter_upwards [Cut.eventual h hs ht] with ω hω
  obtain ⟨n,hn⟩ := hω.exists
  rw [← hn]
  exact Cut.value_nonneg _ _ _ _ _

end
end FirstBatch.IV.Poisson
