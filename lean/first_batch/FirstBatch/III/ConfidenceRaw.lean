import FirstBatch.III.Confidence
import FirstBatch.III.Minimax

/-! # Section 6.2, attainable risk bounds for unprojected randomized estimates

The equivalences below preserve the weak inequality at the requested threshold.
They do not use the existence of an optimizer for an arbitrary loss. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FirstBatch.III

variable {A U X : Type} [Fintype X] {d m : ℕ} {ε δ : ℝ}

/-- For indicator loss, the raw risk is the failure probability averaged
over the observed data, with strict error threshold `ε`. -/
theorem raw_failure (p : Law X) (u : X → Random) (ε L v : ℝ) :
    raw p u (Loss.failure ε) L v =
      ∑ x, ENNReal.ofReal (p x) * (u x).law {z | ε < L * |z-v|} := by
  let E := {z : ℝ | ε < L * |z-v|}
  have hE : MeasurableSet E :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const).abs)).measurableSet
  have h : (fun z : ℝ => ENNReal.ofReal (Loss.failure ε (L * |z-v|))) =
      E.indicator (1 : ℝ → ℝ≥0∞) := by
    funext z
    by_cases hz : ε < L * |z-v| <;> simp [E, Set.indicator, Loss.failure_apply, hz]
  unfold raw expectedLoss
  refine Finset.sum_congr rfl fun x _ => congrArg (ENNReal.ofReal (p x) * ·) ?_
  rw [h, lintegral_indicator_one hE]

/-- Any class of randomized rules closed under output projection has the
same attainable uniform risk bounds with and without projection. -/
theorem raw_guarantees_iff (p : U → Law X) (u : A → U → X → Random) (ℓ : Loss)
    {L B : ℝ} (hL : 0 ≤ L) (v : U → ℝ) (hv : ∀ t, v t ∈ Set.Icc 0 B)
    (hc : ∀ a, ∃ a', ∀ t x, u a' t x = (u a t x).project B) (hδ : 0 ≤ δ) :
    (∃ a, ∀ t, raw (p t) (u a t) ℓ L (v t) ≤ ENNReal.ofReal δ) ↔
      δ ∈ guarantees (fun a t =>
        (p t).mean fun x => (u a t x).avg (score ℓ L B (v t))) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun t => (ENNReal.ofReal_le_ofReal_iff hδ).mp ?_⟩
    rw [← raw_project]
    exact (raw_project_le _ _ _ hL (hv t)).trans (ha t)
  · rintro ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := hc a
    refine ⟨a', fun t => ?_⟩
    rw [show u a' t = _ from funext (ha' t), raw_project]
    exact ENNReal.ofReal_le_ofReal (ha t)

theorem rawFull_guarantees (d m : ℕ) (c : Cost) (ℓ : Loss) (hδ : 0 ≤ δ) :
    (∃ A : FullRule d m, ∀ w, rawFull c ℓ A w ≤ ENNReal.ofReal δ) ↔
      δ ∈ guarantees (fullRisk (d := d) (m := m) c ℓ) :=
  raw_guarantees_iff (fun w : World d => w.2.iid m)
    (fun A : FullRule d m => fun w => A w.1 (table w.2))
    ℓ zero_le_one (fun w => F c w.1 w.2) (B := d) (fun _ => ⟨F_nonneg .., F_le ..⟩)
    (fun a => ⟨fun p D x => (a p D x).project d, fun _ _ => rfl⟩) hδ

theorem rawParity_guarantees (d m : ℕ) (c : Cost) (ℓ : Loss) (hδ : 0 ≤ δ) :
    (∃ A : ParityRule d m, ∀ w, rawParity c ℓ A w ≤ ENNReal.ofReal δ) ↔
      δ ∈ guarantees (parityRisk (d := d) (m := m) c ℓ) :=
  raw_guarantees_iff (fun w : World d => (w.2.iid m).map sampleParity)
    (fun A : ParityRule d m => fun w => A w.1 (table w.2))
    ℓ zero_le_one (fun w => F c w.1 w.2) (B := d) (fun _ => ⟨F_nonneg .., F_le ..⟩)
    (fun a => ⟨fun p D x => (a p D x).project d, fun _ _ => rfl⟩) hδ

theorem rawBern_guarantees (m : ℕ) (ℓ : Loss) {L : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    (∃ A : BernRule m, ∀ t, rawBern ℓ L A t ≤ ENNReal.ofReal δ) ↔
      δ ∈ guarantees (bernRisk (m := m) ℓ L) :=
  raw_guarantees_iff (fun t : Prob => (bern t).iid m) (fun A : BernRule m => fun _ => A)
    ℓ hL (fun t => t.val) (B := 1) (fun t => t.2)
    (fun a => ⟨fun x => (a x).project 1, fun _ _ => rfl⟩) hδ

/-- Version of (11) at every attainable threshold. -/
theorem raw_reduction (hd : 1 ≤ d) (m : ℕ) (c : Cost) (ℓ : Loss) (hδ : 0 ≤ δ) :
    ((∃ A : FullRule d m, ∀ w, rawFull c ℓ A w ≤ ENNReal.ofReal δ) ↔
      ∃ A : BernRule m, ∀ t, rawBern ℓ (Λ d) A t ≤ ENNReal.ofReal δ) ∧
    ((∃ A : ParityRule d m, ∀ w, rawParity c ℓ A w ≤ ENNReal.ofReal δ) ↔
      ∃ A : BernRule m, ∀ t, rawBern ℓ (Λ d) A t ≤ ENNReal.ofReal δ) := by
  rw [rawFull_guarantees d m c ℓ hδ, rawParity_guarantees d m c ℓ hδ,
    rawBern_guarantees m ℓ (L := Λ d) (loss_nonneg (d / 2)) hδ,
    (reduction hd m c ℓ).1, (reduction hd m c ℓ).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The least sample size for the actual unprojected estimators, in both
observation schemes, with the same constants as `confidence_order`. -/
theorem confidence_order_raw (hd : 1 ≤ d) (c : Cost) (he : 0 < ε) (hu : ε ≤ Λ d / 8)
    (hδ : 0 < δ) (hv : δ ≤ 1/8) :
    ∃ m, IsLeast {j | ∃ A : FullRule d j, ∀ w,
        rawFull c (Loss.failure ε) A w ≤ ENNReal.ofReal δ} m ∧
      IsLeast {j | ∃ A : ParityRule d j, ∀ w,
        rawParity c (Loss.failure ε) A w ≤ ENNReal.ofReal δ} m ∧
      sampleScale d ε δ / 216 ≤ m ∧ (m : ℝ) ≤ 9 * sampleScale d ε δ := by
  have hf : {j | ∃ A : FullRule d j, ∀ w,
      rawFull c (Loss.failure ε) A w ≤ ENNReal.ofReal δ} =
      {j | enough c d ε δ j} :=
    Set.ext fun j => rawFull_guarantees d j c _ hδ.le
  have hp : {j | ∃ A : ParityRule d j, ∀ w,
      rawParity c (Loss.failure ε) A w ≤ ENNReal.ofReal δ} =
      {j | δ ∈ guarantees (parityRisk (m := j) (d := d) c (Loss.failure ε))} :=
    Set.ext fun j => rawParity_guarantees d j c _ hδ.le
  rw [hf, hp]
  exact confidence_order hd c he hu hδ hv

end FirstBatch.III
