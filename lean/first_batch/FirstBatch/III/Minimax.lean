import FirstBatch.III.Square

/-! # The literal infimum-supremum with unbounded randomized outputs

An arbitrary output law can have infinite expected loss. Here the raw
nonnegative integral is allowed to be infinite. We prove equality to the
finite projected optimization and hence (11) for this convention too. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace FirstBatch.III

variable {A U X : Type} [Fintype X] {m d : ℕ}

def expectedLoss (ℓ : Loss) (L v : ℝ) (u : Random) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ℓ (L * |z-v|)) ∂u.law

def Random.project (u : Random) (B : ℝ) :=
  u.push (intervalClip 0 B) (continuous_clip 0 B).measurable

theorem expectedLoss_project (ℓ : Loss) (L B v : ℝ) (u : Random) :
    expectedLoss ℓ L v (u.project B) = ENNReal.ofReal (u.avg (score ℓ L B v)) := by
  have h : Measurable (fun z : ℝ => ℓ (L * |z-v|)) :=
    ℓ.mono.measurable.comp (continuous_const.mul ((continuous_id.sub continuous_const).abs)).measurable
  unfold expectedLoss Random.avg
  rw [ofReal_integral_eq_lintegral_ofReal (score_integrable ..)
    (Filter.Eventually.of_forall (fun x => score_nonneg ℓ L B v x))]
  exact lintegral_map h.ennreal_ofReal (continuous_clip 0 B).measurable

def raw (p : Law X) (u : X → Random) (ℓ : Loss) (L v : ℝ) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (p x) * expectedLoss ℓ L v (u x)

theorem raw_project (p : Law X) (u : X → Random) (ℓ : Loss) (L B v : ℝ) :
    raw p (fun x => (u x).project B) ℓ L v =
      ENNReal.ofReal (p.mean (fun x => (u x).avg (score ℓ L B v))) := by
  rw [Law.mean,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (p.nonneg i) ((u i).avg_nonneg (score_nonneg ℓ L B v)))]
  exact sum_congr rfl fun x _ => by rw [expectedLoss_project,ENNReal.ofReal_mul (p.nonneg x)]

theorem raw_project_le (p : Law X) (u : X → Random) (ℓ : Loss) {L B v : ℝ}
    (hL : 0 ≤ L) (hv : v ∈ Set.Icc 0 B) :
    raw p (fun x => (u x).project B) ℓ L v ≤ raw p u ℓ L v := by
  apply sum_le_sum
  intro x _
  rw [expectedLoss_project]
  exact mul_le_mul_left' (score_lintegral ℓ hL hv (u x)) _

private theorem inf_sup_ofReal [Nonempty A] [Nonempty U] (r : A → U → ℝ)
    (hn : ∀ a u, 0 ≤ r a u) (hb : ∀ a, BddAbove (Set.range (r a))) :
    (⨅ a, ⨆ u, ENNReal.ofReal (r a u)) = ENNReal.ofReal (minimax r) := by
  rw [minimax_inf_sup r hn hb,ENNReal.ofReal_iInf]
  apply iInf_congr
  intro a
  have hu : (⨆ u, ENNReal.ofReal (r a u)) ≤ ENNReal.ofReal (⨆ u, r a u) :=
    iSup_le fun u => ENNReal.ofReal_le_ofReal (le_ciSup (hb a) u)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have he := ENNReal.toReal_iSup (f := fun u => ENNReal.ofReal (r a u))
    (fun _ => ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal (hn a _)] at he
  rw [← he,ENNReal.ofReal_toReal ht]

theorem projected_minimax [Nonempty A] [Nonempty U] (p : U → Law X)
    (u : A → U → X → Random) (ℓ : Loss) {L B : ℝ} (hL : 0 ≤ L)
    (v : U → ℝ) (hv : ∀ t, v t ∈ Set.Icc 0 B)
    (hc : ∀ a, ∃ a', ∀ t x, u a' t x = (u a t x).project B) :
    (⨅ a, ⨆ t, raw (p t) (u a t) ℓ L (v t)) =
      ENNReal.ofReal (minimax (fun a t =>
        (p t).mean fun x => (u a t x).avg (score ℓ L B (v t)))) := by
  let r := fun a t => (p t).mean fun x => (u a t x).avg (score ℓ L B (v t))
  have hn (a t) : 0 ≤ r a t :=
    (p t).mean_nonneg fun _ => (risk_bound ..).1
  have hb (a) : BddAbove (Set.range (r a)) := by
    refine ⟨ℓ (|L| * (|B|+B)),?_⟩
    rintro _ ⟨t,rfl⟩
    refine (p t).mean_le (fun x => ((risk_bound ..).2).trans (ℓ.mono ?_))
    rw [abs_of_nonneg (hv t).1]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hv t).2) (abs_nonneg _)
  rw [← inf_sup_ofReal r hn hb]
  apply le_antisymm
  · refine le_iInf fun a => ?_
    obtain ⟨a',ha'⟩ := hc a
    refine iInf_le_of_le a' (iSup_le fun t => le_iSup_of_le t ?_)
    rw [show u a' t = _ from funext (ha' t),raw_project]
  · refine le_iInf fun a => iInf_le_of_le a (iSup_le fun t => le_iSup_of_le t ?_)
    unfold r
    rw [← raw_project]
    exact raw_project_le _ _ _ hL (hv t)

def rawFull (c : Cost) (ℓ : Loss) (A : FullRule d m) (w : World d) : ℝ≥0∞ :=
  raw (w.2.iid m) (A w.1 (table w.2)) ℓ 1 (F c w.1 w.2)

def rawParity (c : Cost) (ℓ : Loss) (A : ParityRule d m) (w : World d) : ℝ≥0∞ :=
  raw ((w.2.iid m).map sampleParity) (A w.1 (table w.2)) ℓ 1 (F c w.1 w.2)

def rawBern (ℓ : Loss) (L : ℝ) (A : BernRule m) (t : Prob) : ℝ≥0∞ :=
  raw ((bern t).iid m) A ℓ L t.val

private theorem in_range (c : Cost) (w : World d) : F c w.1 w.2 ∈ Set.Icc 0 (d : ℝ) :=
  ⟨F_nonneg ..,F_le ..⟩

theorem full_raw_value (d m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ A : FullRule d m, ⨆ w, rawFull c ℓ A w) =
      ENNReal.ofReal (minimax (fullRisk (d := d) (m := m) c ℓ)) := by
  letI : Nonempty (World d) := ⟨Law.point 0,Law.point 0⟩
  exact projected_minimax (fun w : World d => w.2.iid m)
    (fun A : FullRule d m => fun w => A w.1 (table w.2))
    ℓ zero_le_one (fun w => F c w.1 w.2) (in_range c)
    (fun a => ⟨fun p D x => (a p D x).project d,fun _ _ => rfl⟩)

theorem parity_raw_value (d m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ A : ParityRule d m, ⨆ w, rawParity c ℓ A w) =
      ENNReal.ofReal (minimax (parityRisk (d := d) (m := m) c ℓ)) := by
  letI : Nonempty (World d) := ⟨Law.point 0,Law.point 0⟩
  exact projected_minimax (fun w : World d => (w.2.iid m).map sampleParity)
    (fun A : ParityRule d m => fun w => A w.1 (table w.2))
    ℓ zero_le_one (fun w => F c w.1 w.2) (in_range c)
    (fun a => ⟨fun p D x => (a p D x).project d,fun _ _ => rfl⟩)

theorem bern_raw_value (m : ℕ) (ℓ : Loss) (L : ℝ) (hL : 0 ≤ L) :
    (⨅ A : BernRule m, ⨆ t, rawBern ℓ L A t) =
      ENNReal.ofReal (minimax (bernRisk (m := m) ℓ L)) :=
  projected_minimax (fun t : Prob => (bern t).iid m) (fun A : BernRule m => fun _ => A)
    ℓ hL Subtype.val (fun t => t.2)
    (fun a => ⟨fun x => (a x).project 1,fun _ _ => rfl⟩)

/-- Equation (11) with the infimum and supremum taken over the raw risks
of all real-valued randomized rules. -/
theorem theorem7 (hd : 1 ≤ d) (m : ℕ) (c : Cost) (ℓ : Loss) :
    (⨅ A : FullRule d m, ⨆ w, rawFull c ℓ A w) = (⨅ A : BernRule m, ⨆ t, rawBern ℓ (Λ d) A t) ∧
    (⨅ A : ParityRule d m, ⨆ w, rawParity c ℓ A w) = (⨅ A : BernRule m, ⨆ t, rawBern ℓ (Λ d) A t) := by
  obtain ⟨hf,hp⟩ := theorem7_reduction hd m c ℓ
  rw [full_raw_value,parity_raw_value,bern_raw_value m ℓ (Λ d) (loss_nonneg _),hf,hp]
  exact ⟨rfl,rfl⟩

theorem theorem7_raw_square (hd : 1 ≤ d) (m : ℕ) (c : Cost) :
    (⨅ A : FullRule d m, ⨆ w, rawFull c Loss.square A w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) ∧
    (⨅ A : ParityRule d m, ⨆ w, rawParity c Loss.square A w) =
      ENNReal.ofReal (Λ d ^ 2 / (4 * (1+Real.sqrt m)^2)) := by
  obtain ⟨hf,hp⟩ := theorem7_square hd m c
  rw [full_raw_value,parity_raw_value,hf,hp]
  exact ⟨rfl,rfl⟩

end FirstBatch.III
