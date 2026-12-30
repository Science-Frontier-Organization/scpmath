import FirstBatch.III.Decisions
import FirstBatch.III.Samples

/-! # Equality of the three minimax experiments (equation 11)

We prove the stronger statement that the sets of achievable uniform risk
bounds coincide. This does not require existence of a minimax estimator for
an arbitrary monotone loss. -/

noncomputable section
open MeasureTheory
namespace FirstBatch.III

variable {m d : ℕ}

abbrev FullRule (d m : ℕ) := Law (Word d) → Report d → (Fin m → Word d) → Random
abbrev ParityRule (d m : ℕ) := Law (Word d) → Report d → Word m → Random
abbrev BernRule (m : ℕ) := Word m → Random
abbrev World (d : ℕ) := Law (Word d) × Law (Word d)

def fullRisk (c : Cost) (ℓ : Loss) (A : FullRule d m) (u : World d) :=
  (u.2.iid m).mean fun x => (A u.1 (table u.2) x).avg (score ℓ 1 d (F c u.1 u.2))

def parityRisk (c : Cost) (ℓ : Loss) (A : ParityRule d m) (u : World d) :=
  ((u.2.iid m).map sampleParity).mean fun x =>
    (A u.1 (table u.2) x).avg (score ℓ 1 d (F c u.1 u.2))

def bernRisk (ℓ : Loss) (L : ℝ) (A : BernRule m) (t : Prob) :=
  ((bern t).iid m).mean fun x => (A x).avg (score ℓ L 1 t.val)

def guarantees {A P : Type} (risk : A → P → ℝ) : Set ℝ :=
  {r | ∃ a, ∀ p, risk a p ≤ r}

def minimax {A P : Type} (risk : A → P → ℝ) := sInf (guarantees risk)

theorem minimax_inf_sup {A P : Type} [Nonempty A] [Nonempty P] (risk : A → P → ℝ)
    (hn : ∀ a p, 0 ≤ risk a p) (hb : ∀ a, BddAbove (Set.range (risk a))) :
    minimax risk = ⨅ a, ⨆ p, risk a p := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨a⟩ := ‹Nonempty A›
  have hr (a) : 0 ≤ ⨆ p, risk a p := (hn a p).trans (le_ciSup (hb a) p)
  have hsup (a) : (⨆ p, risk a p) ∈ guarantees risk := ⟨a,fun p => le_ciSup (hb a) p⟩
  have hg : BddBelow (guarantees risk) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,hx⟩
    exact (hn x p).trans (hx p)
  have hi : BddBelow (Set.range fun x => ⨆ p, risk x p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact hr x
  unfold minimax
  apply le_antisymm (le_ciInf fun x => csInf_le hg (hsup x))
  refine le_csInf ⟨_,hsup a⟩ ?_
  rintro _ ⟨x,hx⟩
  exact (ciInf_le hi x).trans (ciSup_le hx)

theorem risk_bound (ℓ : Loss) (L B v : ℝ) (u : Random) :
    0 ≤ u.avg (score ℓ L B v) ∧ u.avg (score ℓ L B v) ≤ ℓ (|L| * (|B| + |v|)) := by
  refine ⟨u.avg_nonneg (score_nonneg ℓ L B v), ?_⟩
  exact (u.avg_mono (score_integrable ..) (integrable_const _)
    (score_bound ℓ L B v)).trans_eq (u.avg_const _)

private theorem push_le (u : Random) (f : ℝ → ℝ) (hf : Measurable f) (ℓ : Loss)
    {L B v L' B' v' : ℝ} (h : ∀ z, score ℓ L B v (f z) ≤ score ℓ L' B' v' z) :
    (u.push f hf).avg (score ℓ L B v) ≤ u.avg (score ℓ L' B' v') := by
  rw [Random.avg_push _ _ _ (score_measurable ..)]
  refine u.avg_mono ?_ (score_integrable ..) h
  apply u.bounded ((score_measurable ..).comp hf) (ℓ (|L| * (|B|+|v|)))
  intro z
  rw [Function.comp_apply, abs_of_nonneg (score_nonneg ..)]
  exact score_bound ..

def fromParity (A : ParityRule d m) : FullRule d m :=
  fun p D x => A p D (sampleParity x)

theorem fromParity_risk (A : ParityRule d m) (c : Cost) (ℓ : Loss) (u : World d) :
    fullRisk c ℓ (fromParity A) u = parityRisk c ℓ A u := by
  rw [parityRisk, Law.mean_map]
  rfl

/-- Reconstruct the cost after projecting the Bernoulli estimate to the feasible interval. -/
def fromBern (hd : 1 ≤ d) (c : Cost) (A : BernRule m) : ParityRule d m := by
  classical
  exact fun p D x => if hv : Valid D then
    (A x).push (fun z => F c p (project D (intervalClip 0 1 z)))
      ((project_continuous hd c p hv).comp (continuous_clip 0 1)).measurable
    else Random.point 0

theorem fromBern_risk (hd : 1 ≤ d) (c : Cost) (ℓ : Loss) (A : BernRule m) (u : World d) :
    parityRisk c ℓ (fromBern hd c A) u ≤ bernRisk ℓ (Λ d) A (θ u.2) := by
  have hv : Valid (table u.2) := ⟨u.2,rfl⟩
  rw [parityRisk, parity_observations, bernRisk]
  apply Law.mean_mono
  intro x
  simp only [fromBern, dif_pos hv]
  apply push_le
  intro z
  unfold score
  apply ℓ.mono
  have hc : F c u.1 (project (table u.2) (intervalClip 0 1 z)) ∈ Set.Icc (0:ℝ) d :=
    ⟨F_nonneg .., F_le ..⟩
  rw [one_mul, clip_eq hc]
  exact project_error hd c u.1 u.2 _

private theorem divide_error (L x : ℝ) (t : Prob) (hL : 0 ≤ L) :
    L * |intervalClip 0 1 (x/L) - t.val| ≤ |x - L*t.val| := by
  rcases hL.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact abs_nonneg _
  have he := clip_lip 0 1 (x/L) t.val
  rw [clip_eq t.2] at he
  refine (mul_le_mul_of_nonneg_left he h.le).trans_eq ?_
  calc
    _ = |L| * |x / L - t.val| := by rw [abs_of_pos h]
    _ = _ := by rw [← abs_mul, mul_sub, mul_div_cancel₀ _ h.ne']

/-- Reverse simulation on the one extremizing family. The same public report
is supplied for every parameter. Division at zero is harmless. -/
def toBern (A : FullRule d m) (p : Law (Word d)) : BernRule m :=
  fun w => Random.blend (simulate d w) fun x =>
    (A p (table (parityLaw d 0)) x).push (fun z => intervalClip 0 d z / Λ d)
      ((continuous_clip 0 d).div_const _).measurable

theorem toBern_risk (hd : 1 ≤ d) (c : Cost) (ℓ : Loss) (A : FullRule d m)
    (p : Law (Word d)) (hp : ∀ t : Prob, F c p (family d t) = t.val * Λ d) (t : Prob) :
    bernRisk ℓ (Λ d) (toBern A p) t ≤ fullRisk c ℓ A (p, family d t) := by
  have hD : table (family d t) = table (parityLaw d 0) :=
    (shift_table (Shift.from_left _ _ t) hd).symm
  simp only [fullRisk, hp, hD, simulation, bernRisk]
  apply Law.mean_mono
  intro w
  unfold toBern
  rw [Random.avg_blend _ _ (score_integrable ..)]
  apply Law.mean_mono
  intro x
  apply push_le
  intro z
  unfold score
  apply ℓ.mono
  rw [one_mul, mul_comm t.val]
  exact divide_error _ _ _ (loss_nonneg _)

theorem reduction (hd : 1 ≤ d) (m : ℕ) (c : Cost) (ℓ : Loss) :
    guarantees (fullRisk (d := d) (m := m) c ℓ) = guarantees (bernRisk (m := m) ℓ (Λ d)) ∧
    guarantees (parityRisk (d := d) (m := m) c ℓ) = guarantees (bernRisk (m := m) ℓ (Λ d)) := by
  have h₁ : guarantees (parityRisk (d := d) (m := m) c ℓ) ⊆
      guarantees (fullRisk (d := d) (m := m) c ℓ) := by
    rintro r ⟨A,hA⟩
    exact ⟨fromParity A,fun u => (fromParity_risk A c ℓ u).trans_le (hA u)⟩
  have h₂ : guarantees (fullRisk (d := d) (m := m) c ℓ) ⊆
      guarantees (bernRisk (m := m) ℓ (Λ d)) := by
    rintro r ⟨A,hA⟩
    obtain ⟨p,hp⟩ := theorem1_family hd
    exact ⟨toBern A p, fun t => (toBern_risk hd c ℓ A p (hp c) t).trans (hA _)⟩
  have h₃ : guarantees (bernRisk (m := m) ℓ (Λ d)) ⊆
      guarantees (parityRisk (d := d) (m := m) c ℓ) := by
    rintro r ⟨A,hA⟩
    exact ⟨fromBern hd c A, fun u => (fromBern_risk hd c ℓ A u).trans (hA _)⟩
  exact ⟨Set.Subset.antisymm h₂ (h₃.trans h₁), Set.Subset.antisymm (h₁.trans h₂) h₃⟩

/-- Theorem 7, equation (11), with arbitrary randomized rules. -/
theorem theorem7_reduction (hd : 1 ≤ d) (m : ℕ) (c : Cost) (ℓ : Loss) :
    minimax (fullRisk (d := d) (m := m) c ℓ) = minimax (bernRisk (m := m) ℓ (Λ d)) ∧
    minimax (parityRisk (d := d) (m := m) c ℓ) = minimax (bernRisk (m := m) ℓ (Λ d)) := by
  obtain ⟨hf,hp⟩ := reduction hd m c ℓ
  exact ⟨congrArg sInf hf, congrArg sInf hp⟩

end FirstBatch.III
