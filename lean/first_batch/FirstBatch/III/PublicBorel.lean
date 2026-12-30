import FirstBatch.III.Minimax
import Mathlib.MeasureTheory.Measure.Prod

/-! # Section 6.2 with jointly Borel public inputs

The finite sample alphabet is discrete. For each sample we require a Borel
probability kernel in the pair consisting of the control law and all public
treatment tables. Even inconsistent reports are included in the domain. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FirstBatch.III.Public

variable {d m : ℕ} {X : Type}

scoped instance lawMeasurable [Fintype X] : MeasurableSpace (Law X) := borel _
scoped instance lawBorel [Fintype X] : BorelSpace (Law X) := ⟨rfl⟩
local instance lawT2 [Fintype X] : T2Space (Law X) :=
  inferInstanceAs (T2Space ↥(stdSimplex ℝ X))
local instance lawSecond [Fintype X] : SecondCountableTopology (Law X) :=
  inferInstanceAs (SecondCountableTopology ↥(stdSimplex ℝ X))

/-- Each cost sublevel is the image of a compact set of joint tables. -/
theorem measurable_F (c : Cost) :
    Measurable (fun w : World d => F c w.1 w.2) := by
  apply measurable_of_Iic
  intro r
  let marg : Law (Word d × Word d) → World d :=
    fun w => (w.map Prod.fst, w.map Prod.snd)
  have hm : Continuous marg :=
    ((Law.continuous_map Prod.fst).subtype_mk _).prodMk
      ((Law.continuous_map Prod.snd).subtype_mk _)
  have he : (fun w : World d => F c w.1 w.2) ⁻¹' Set.Iic r =
      marg '' {w | w.mean c.fare ≤ r} := by
    ext z
    constructor
    · intro h
      obtain ⟨w, hw, hw', _⟩ := optimal c.fare z.1 z.2
      exact ⟨w, hw'.trans_le h, Prod.ext hw.1 hw.2⟩
    · rintro ⟨w, hw, rfl⟩
      exact (transport_le c.fare (show Coupling (marg w).1 (marg w).2 w from ⟨rfl,rfl⟩)).trans hw
  rw [he]
  exact ((isClosed_le (Law.continuous_mean c.fare) continuous_const).isCompact.image hm).isClosed.measurableSet

abbrev Reports (d : ℕ) := {D : Report d // Valid D}

theorem valid_measurable : MeasurableSet {D : Report d | Valid D} :=
  (isCompact_range continuous_report).isClosed.measurableSet

theorem lower_measurable :
    Measurable (fun D : Reports d => (θ (endpoints D.2).lo).val) := by
  apply measurable_of_Iic
  intro r
  have he : (fun D : Reports d => (θ (endpoints D.2).lo).val) ⁻¹' Set.Iic r =
      Subtype.val ⁻¹' (table '' {q : Law (Word d) | (θ q).val ≤ r}) := by
    ext D
    constructor
    · intro h
      exact ⟨_, h, (endpoints D.2).left⟩
    · rintro ⟨q, hq, ht⟩
      exact ((endpoints D.2).bounds q ht).1.trans hq
  rw [he]
  exact measurable_subtype_coe
    ((isClosed_le continuous_theta continuous_const).isCompact.image continuous_report).isClosed.measurableSet

theorem upper_measurable :
    Measurable (fun D : Reports d => (θ (endpoints D.2).hi).val) := by
  apply measurable_of_Ici
  intro r
  have he : (fun D : Reports d => (θ (endpoints D.2).hi).val) ⁻¹' Set.Ici r =
      Subtype.val ⁻¹' (table '' {q : Law (Word d) | r ≤ (θ q).val}) := by
    ext D
    constructor
    · intro h
      exact ⟨_, h, (endpoints D.2).right⟩
    · rintro ⟨q, hq, ht⟩
      exact le_trans hq ((endpoints D.2).bounds q ht).2
  rw [he]
  exact measurable_subtype_coe
    ((isClosed_le continuous_const continuous_theta).isCompact.image continuous_report).isClosed.measurableSet

/-- The report and the odd mass determine the entire law. Recover it by
the Borel inverse on the compact image of this map. -/
theorem project_measurable (hd : 1 ≤ d) :
    Measurable (fun z : Reports d × ℝ => project z.1.val z.2) := by
  let code := fun q : Law (Word d) => (table q, (θ q).val)
  have hc : Continuous code := continuous_report.prodMk continuous_theta
  have hi : Function.Injective code := fun p q h =>
    table_unique hd (congrArg Prod.fst h) (Subtype.ext (congrArg Prod.snd h))
  apply (hc.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp
  have hx : (code ∘ (fun z : Reports d × ℝ => project z.1.val z.2)) =
      fun z => (z.1.val, intervalClip (θ (endpoints z.1.2).lo).val
        (θ (endpoints z.1.2).hi).val z.2) := by
    funext z
    exact Prod.ext (project_spec z.1.2 z.2).1 (project_spec z.1.2 z.2).2
  rw [hx]
  exact (measurable_subtype_coe.comp measurable_fst).prodMk
    ((lower_measurable.comp measurable_fst).max
      ((upper_measurable.comp measurable_fst).min measurable_snd))

abbrev Input (d : ℕ) := Law (Word d) × Report d

/-- The kernel criterion on the public arguments for each discrete observation. -/
def Kernel (A : Law (Word d) → Report d → X → Random) : Prop :=
  ∀ x s, MeasurableSet s → Measurable (fun v : Input d => (A v.1 v.2 x).law s)

theorem fromBern_kernel (hd : 1 ≤ d) (c : Cost) (A : BernRule m) :
    Kernel (fromBern hd c A) := by
  intro x s hs
  let S : Set (Input d) := {u | Valid u.2}
  have hS : MeasurableSet S := measurable_snd valid_measurable
  apply measurable_of_restrict_of_restrict_compl hS
  · let f : S × ℝ → ℝ := fun w =>
      F c w.1.val.1 (project w.1.val.2 (intervalClip 0 1 w.2))
    have hD : Measurable (fun w : S × ℝ => (⟨w.1.val.2, w.1.2⟩ : Reports d)) :=
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
    have hp : Measurable (fun w : S × ℝ => w.1.val.1) :=
      measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
    let e : S × ℝ → Reports d × ℝ :=
      fun w => (⟨w.1.val.2, w.1.2⟩, intervalClip 0 1 w.2)
    have he : Measurable e := hD.prodMk ((continuous_clip 0 1).measurable.comp measurable_snd)
    let q : S × ℝ → Law (Word d) := (fun z : Reports d × ℝ => project z.1.val z.2) ∘ e
    have hq : Measurable q := (project_measurable hd).comp he
    let world : S × ℝ → World d := fun z => (z.1.val.1, q z)
    have hw : Measurable world := hp.prodMk hq
    have hf : Measurable f := by
      change Measurable ((fun v : World d => F c v.1 v.2) ∘ world)
      exact (measurable_F (d := d) c).comp hw
    have h := measurable_measure_prodMk_left (ν := (A x).law) (hf hs)
    have eq : S.restrict (fun u : Input d => (fromBern hd c A u.1 u.2 x).law s) =
        fun v : S => (A x).law (Prod.mk v ⁻¹' (f ⁻¹' s)) := by
      funext v
      have hv : Valid v.val.2 := v.2
      simp only [Set.restrict_apply, fromBern, dif_pos hv, Random.push]
      exact Measure.map_apply ((project_continuous hd c v.val.1 hv).comp
        (continuous_clip 0 1)).measurable hs
    rw [eq]
    exact h
  · have he : Sᶜ.restrict (fun v : Input d => (fromBern hd c A v.1 v.2 x).law s) =
        fun _ => (Random.point 0).law s := by
      funext v
      have hv : ¬ Valid v.val.2 := v.2
      simp only [Set.restrict_apply, fromBern, dif_neg hv]
    rw [he]
    exact measurable_const

theorem Kernel.fromParity {A : ParityRule d m} (hA : Kernel A) :
    Kernel (FirstBatch.III.fromParity A) :=
  fun x s hs => hA (sampleParity x) s hs

def clipped (A : Law (Word d) → Report d → X → Random) :=
  fun p D x => (A p D x).project d

theorem Kernel.clipped {A : Law (Word d) → Report d → X → Random} (hA : Kernel A) :
    Kernel (Public.clipped A) := by
  intro x s hs
  have hm := (continuous_clip 0 d).measurable
  have he : (fun v : Input d => (Public.clipped A v.1 v.2 x).law s) =
      (fun v : Input d => (A v.1 v.2 x).law (intervalClip 0 d ⁻¹' s)) := by
    funext v
    exact Measure.map_apply hm hs
  rw [he]
  exact hA x _ (hm hs)

abbrev Full (d m : ℕ) := {A : FullRule d m // Kernel A}
abbrev Parity (d m : ℕ) := {A : ParityRule d m // Kernel A}

/-- A Bernoulli procedure yields two jointly Borel estimators with the same
pointwise risk bound, using all paths or the parities alone. -/
theorem simulate (hd : 1 ≤ d) (c : Cost) (ℓ : Loss) (A : BernRule m) :
    ∃ B : Full d m, ∃ C : Parity d m, ∀ w : World d,
      rawFull c ℓ B.val w = rawParity c ℓ C.val w ∧
      rawParity c ℓ C.val w ≤ rawBern ℓ (Λ d) A (θ w.2) := by
  let T := fromBern hd c A
  have hT : Kernel T := fromBern_kernel hd c A
  refine ⟨⟨clipped (fromParity T), hT.fromParity.clipped⟩, ⟨clipped T, hT.clipped⟩, ?_⟩
  intro w
  have hp : rawParity c ℓ (clipped T) w = ENNReal.ofReal (parityRisk c ℓ T w) :=
    raw_project _ (T w.1 (table w.2)) _ _ _ _
  have hf : rawFull c ℓ (clipped (fromParity T)) w =
      ENNReal.ofReal (fullRisk c ℓ (fromParity T) w) :=
    raw_project _ (fromParity T w.1 (table w.2)) _ _ _ _
  have hb : ENNReal.ofReal (bernRisk ℓ (Λ d) A (θ w.2)) ≤ rawBern ℓ (Λ d) A (θ w.2) := by
    have h := raw_project_le ((bern (θ w.2)).iid m) A ℓ (L := Λ d)
      (B := 1) (v := (θ w.2).val) (loss_nonneg _) (θ w.2).2
    rw [raw_project] at h
    exact h
  refine ⟨hf.trans ((congrArg ENNReal.ofReal (fromParity_risk T c ℓ w)).trans hp.symm), ?_⟩
  exact hp.trans_le ((ENNReal.ofReal_le_ofReal (fromBern_risk hd c ℓ A w)).trans hb)

/-- Equation (11) remains true when both estimators are required to be
probability kernels in the public parameters for every possible sample. -/
theorem theorem7_borel (hd : 1 ≤ d) (m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ B : Full d m, ⨆ w, rawFull c ℓ B.val w) =
      (⨅ A : BernRule m, ⨆ t, rawBern ℓ (Λ d) A t) ∧
    (⨅ C : Parity d m, ⨆ w, rawParity c ℓ C.val w) =
      (⨅ A : BernRule m, ⨆ t, rawBern ℓ (Λ d) A t) := by
  obtain ⟨hf, hp⟩ := theorem7 hd m c ℓ
  constructor
  · apply le_antisymm
    · refine le_iInf fun A => ?_
      obtain ⟨B, _, h⟩ := simulate hd c ℓ A
      exact iInf_le_of_le B (iSup_le fun w =>
        le_iSup_of_le (θ w.2) ((h w).1.trans_le (h w).2))
    · rw [← hf]
      exact le_iInf fun B => iInf_le _ B.val
  · apply le_antisymm
    · refine le_iInf fun A => ?_
      obtain ⟨_, C, h⟩ := simulate hd c ℓ A
      exact iInf_le_of_le C (iSup_le fun w => le_iSup_of_le (θ w.2) (h w).2)
    · rw [← hp]
      exact le_iInf fun C => iInf_le _ C.val

/-- The squared-error formula under the same measurability requirement. -/
theorem theorem7_borel_square (hd : 1 ≤ d) (m : ℕ) (c : Cost) :
    (⨅ B : Full d m, ⨆ w, rawFull c Loss.square B.val w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) ∧
    (⨅ C : Parity d m, ⨆ w, rawParity c Loss.square C.val w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) := by
  obtain ⟨hf, hp⟩ := theorem7_borel hd m c Loss.square
  have hb := (theorem7 hd m c Loss.square).1.symm.trans (theorem7_raw_square hd m c).1
  exact ⟨hf.trans hb, hp.trans hb⟩

end FirstBatch.III.Public
