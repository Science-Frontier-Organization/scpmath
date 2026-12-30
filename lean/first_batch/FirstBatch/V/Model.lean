import FirstBatch.V.Patience
import FirstBatch.V.Budget

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

/-! Positive finite times are represented literally. The code 0 means ∞,
never a zero-cost round. A cap is 'none' for infinity, 'some 0' for zero.
The two unit interval coordinates of a trial are the latent response and
a fresh independent random seed respectively. -/
abbrev Case := ℕ × I
abbrev Trial := Case × I
abbrev Cap := Option ℕ
abbrev experiment (P : Measure Case) : Measure Trial := P.prod volume
def marginal (P : Measure Case) := P.map Prod.fst
instance prob_marginal (P : Measure Case) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (marginal P) := ⟨by
      rw [marginal,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

def outcome (x : Case) : ℝ := x.2
def target (P : Measure Case) := ∫ x, outcome x ∂P

abbrev hit (t K : ℕ) := 0 < t ∧ t ≤ K
def billed (t K : ℕ) := if hit t K then t else K
def cutoff (D : Cap) (n : ℕ) := min (D.getD n) n
abbrev visible (D : Cap) (t : ℕ) := 0 < t ∧ t ≤ D.getD t
def latent (D : Cap) (t : ℕ) : ℝ := if visible D t then 0 else 1
def visibleY (D : Cap) (x : Case) := if visible D x.1 then outcome x else 0
def mass (D : Cap) (F : Measure ℕ) := ∫ t, latent D t ∂F
def lowerMean (D : Cap) (P : Measure Case) := ∫ x, visibleY D x ∂P
def root (H t : ℕ) := √(billed t H : ℝ)
def half (H : ℕ) (F : Measure ℕ) := ∫ t, root H t ∂F
def weight (b : ℝ) (t : ℕ) := if t = 0 then 1 else min 1 (√(t:ℝ) / √b)
def rate (b : ℝ) (F : Measure ℕ) := ∫ t, weight b t ∂F

variable {t H k : ℕ} {D : Cap}

@[simp] theorem cutoff_none (n : ℕ) : cutoff none n = n := by simp [cutoff]
@[simp] theorem cutoff_some (d n : ℕ) : cutoff (some d) n = min d n := rfl
theorem cutoff_le (D : Cap) (n : ℕ) : cutoff D n ≤ n := min_le_right _ _
theorem cutoff_visible (D : Cap) (n : ℕ) : hit t (cutoff D n) ↔ visible D t ∧ t ≤ n := by
  cases D <;> simp [hit,visible,le_min_iff,and_assoc]

theorem billed_pos (hk : 0 < k) (t : ℕ) : 0 < billed t k := by
  unfold billed
  split_ifs with h
  · exact h.1
  · exact hk

theorem billed_le (t k : ℕ) : billed t k ≤ k := by
  unfold billed
  split_ifs with h
  · exact h.2
  · exact le_rfl

theorem billed_combine (t : ℕ) (hk : k ≤ H) :
    min (billed t H) k = billed t k := by
  simp only [billed,hit,min_def]
  split_ifs <;> omega

theorem billed_root (H t : ℕ) : 0 ≤ root H t ∧ root H t ≤ √(H:ℝ) :=
  ⟨sqrt_nonneg _,Real.sqrt_le_sqrt (by exact_mod_cast billed_le t H)⟩

theorem billed_one (h : 1 ≤ H) (t : ℕ) : 1 ≤ root H t :=
  Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ billed t H from billed_pos h t)

@[fun_prop] theorem measurable_outcome : Measurable outcome :=
  measurable_subtype_coe.comp measurable_snd

@[fun_prop] theorem measurable_visible (D : Cap) : Measurable (visibleY D) := by
  have h : MeasurableSet {x : Case | visible D x.1} :=
    measurable_fst ((Set.to_countable {t | visible D t}).measurableSet)
  exact Measurable.ite h measurable_outcome measurable_const

theorem outcome_range (x : Case) : 0 ≤ outcome x ∧ outcome x ≤ 1 := x.2.2
theorem latent_range (D : Cap) (t : ℕ) : 0 ≤ latent D t ∧ latent D t ≤ 1 := by
  unfold latent
  split_ifs <;> norm_num
theorem visible_range (D : Cap) (x : Case) : 0 ≤ visibleY D x ∧ visibleY D x ≤ 1 := by
  unfold visibleY
  split_ifs
  · exact outcome_range _
  · norm_num

theorem weight_range (b : ℝ) (t : ℕ) : 0 ≤ weight b t ∧ weight b t ≤ 1 := by
  unfold weight
  split_ifs
  · norm_num
  exact ⟨by positivity,min_le_left _ _⟩

theorem weight_sq {b : ℝ} (hb : 0 < b) (ht : 0 < t) :
    weight b t ^ 2 ≤ t / b := by
  have h : weight b t ≤ √(t:ℝ) / √b := by simp [weight,ht.ne']
  have q := pow_le_pow_left₀ (weight_range b t).1 h 2
  rwa [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hb.le] at q

theorem marginal_integral (P : Measure Case) (f : ℕ → ℝ) :
    ∫ t, f t ∂marginal P = ∫ x, f x.1 ∂P :=
  integral_map measurable_fst.aemeasurable (measurable_of_countable f).aestronglyMeasurable

theorem int01 {f : α → ℝ} (μ : Measure α) [IsProbabilityMeasure μ] (m : Measurable f)
    (r : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 :=
  ⟨integral_nonneg fun x => (r x).1, by
    simpa using integral_mono (bounded_int m r (μ:=μ)) (integrable_const (1:ℝ)) (fun x => (r x).2)⟩

theorem target_range (P : Measure Case) [IsProbabilityMeasure P] :
    0 ≤ target P ∧ target P ≤ 1 := int01 P measurable_outcome outcome_range

theorem rate_range (F : Measure ℕ) [IsProbabilityMeasure F] (b : ℝ) :
    0 ≤ rate b F ∧ rate b F ≤ 1 := int01 F (measurable_of_countable _) (weight_range b)

theorem mass_range (F : Measure ℕ) [IsProbabilityMeasure F] (D : Cap) :
    0 ≤ mass D F ∧ mass D F ≤ 1 := int01 F (measurable_of_countable _) (latent_range D)

theorem interval (P : Measure Case) [IsProbabilityMeasure P] (D : Cap) :
    0 ≤ lowerMean D P ∧ lowerMean D P ≤ target P ∧
    target P ≤ lowerMean D P + mass D (marginal P) ∧
    lowerMean D P + mass D (marginal P) ≤ 1 := by
  have i := bounded_int (μ:=P) (measurable_visible D) (visible_range D)
  have j := bounded_int (μ:=P) measurable_outcome outcome_range
  have k := bounded_int (μ:=P) ((measurable_of_countable (latent D)).comp measurable_fst)
    (C:=1) (fun x => latent_range D x.1)
  have hi (x : Case) : visibleY D x ≤ outcome x ∧
      outcome x ≤ visibleY D x + latent D x.1 ∧ visibleY D x + latent D x.1 ≤ 1 := by
    simp only [visibleY,latent]
    have := outcome_range x
    split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩
  unfold lowerMean target mass
  rw [marginal_integral]
  erw [← integral_add i k]
  refine ⟨integral_nonneg (fun x => (visible_range D x).1),integral_mono i j (fun x => (hi x).1),
    integral_mono j (i.add k) (fun x => (hi x).2.1),?_⟩
  simpa using integral_mono (i.add k) (integrable_const (1:ℝ)) (fun x => (hi x).2.2)

end
end FirstBatch.V
