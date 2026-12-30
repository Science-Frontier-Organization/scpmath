import FirstBatch.IV.TimeChange
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic

/-! # The actual pointer law

We use a countable product of finite uniform distributions, indexed by
slots rather than endpoint pairs. The adder, the passage time, and all
uniform-open path events at a fixed scale depend on finite cylinders.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section

abbrev Sample (b : ℕ) := (p : ℕ × Fin b) → Fin (p.1+1)
def history {b : ℕ} (ω : Sample b) : History b := fun i j => ω (i,j)

variable {b : ℕ}

def slotMeasure (p : ℕ × Fin b) : Measure (Fin (p.1+1)) :=
  (PMF.uniformOfFintype (Fin (p.1+1))).toMeasure

instance (p : ℕ × Fin b) : IsProbabilityMeasure (slotMeasure p) := by
  unfold slotMeasure
  infer_instance

def pointerLaw (b : ℕ) : Measure (Sample b) :=
  Measure.infinitePi (slotMeasure (b := b))

instance (b : ℕ) : IsProbabilityMeasure (pointerLaw b) := by
  unfold pointerLaw
  infer_instance

theorem pointer_box (s : Finset (ℕ × Fin b)) (t : ∀ p : ℕ × Fin b, Set (Fin (p.1+1))) :
    pointerLaw b (Set.pi (s : Set (ℕ × Fin b)) t) =
      ∏ p ∈ s, slotMeasure p (t p) :=
  Measure.infinitePi_pi _ fun _ _ => Set.to_countable _ |>.measurableSet

lemma pointer_projection (p : ℕ × Fin b) (s : Set (Fin (p.1+1))) :
    pointerLaw b {ω | ω p ∈ s} = slotMeasure p s := by
  let t : ∀ q : ℕ × Fin b, Set (Fin (q.1+1)) := fun q =>
    if h : q = p then h.symm ▸ s else Set.univ
  have ht : t p = s := by simp [t]
  have he : {ω : Sample b | ω p ∈ s} = Set.pi (({p} : Finset _):Set _) t := by
    ext ω
    simp [Set.mem_pi, ht]
  rw [he, pointer_box, prod_singleton, ht]

theorem pointer_uniform (p : ℕ × Fin b) (k : Fin (p.1+1)) :
    pointerLaw b {ω | ω p = k} = ((p.1 : ℝ≥0∞)+1)⁻¹ := by
  change pointerLaw b {ω | ω p ∈ ({k} : Set _)} = _
  rw [pointer_projection, slotMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp

theorem pointers_independent (b : ℕ) :
    iIndepFun (β := fun p : ℕ × Fin b => Fin (p.1+1))
      (fun p (ω : Sample b) => ω p) (pointerLaw b) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t _
  have he : (⋂ p ∈ s, (fun ω : Sample b => ω p) ⁻¹' t p) =
      Set.pi (s : Set (ℕ × Fin b)) t := by
    ext ω
    simp [Set.mem_pi]
  rw [he, pointer_box]
  exact prod_congr rfl fun p _ => (pointer_projection p (t p)).symm

/-- Restriction to any finite set of slots, with all dependencies retained. -/
theorem pointer_marginal (s : Finset (ℕ × Fin b)) :
    (pointerLaw b).map s.restrict = Measure.pi (fun p : s => slotMeasure p.val) :=
  Measure.infinitePi_map_restrict _

lemma finite_observable {E : Set (Sample b)} (s : Finset (ℕ × Fin b))
    (h : ∀ x ∈ E, ∀ y : Sample b, (∀ p ∈ s, x p = y p) → y ∈ E) :
    MeasurableSet E := by
  let r : Sample b → (∀ p : s, Fin (p.val.1+1)) := s.restrict
  have he : E = r ⁻¹' (r '' E) := by
    ext x
    refine ⟨fun hx => ⟨x,hx,rfl⟩, ?_⟩
    rintro ⟨y,hy,hxy⟩
    exact h y hy x fun p hp => congrFun hxy ⟨p,hp⟩
  rw [he]
  exact s.measurable_restrict ((r '' E).to_countable.measurableSet)

lemma adder_congr_prefix {x y : Sample b} {N : ℕ}
    (he : ∀ p ∈ slots b N, x p = y p) {m : ℕ} (hm : m ≤ N) :
    adder (history x) m = adder (history y) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ i =>
      rw [adder_succ, adder_succ, ih i (Nat.lt_succ_self i) (by omega)]
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      have hp : history x i j = history y i j := he (i,j) ((mem_slots _ _ _).mpr hm)
      rw [hp]
      exact ih _ (history y i j).isLt ((history y i j).isLt.le.trans hm)

lemma L_congr_prefix {x y : Sample b} {N : ℕ}
    (he : ∀ p ∈ slots b N, x p = y p) {m : ℕ} (hm : m ≤ N) :
    L (history x) m = L (history y) m := by
  rw [L, L, adder_congr_prefix he hm]

@[measurability] lemma measurable_adder (b n : ℕ) :
    Measurable (fun ω : Sample b => adder (history ω) n) := by
  intro s _
  apply finite_observable (slots b n)
  intro x hx y he
  change adder (history y) n ∈ s
  rwa [← adder_congr_prefix he le_rfl]

@[measurability] lemma measurable_L (b n : ℕ) :
    Measurable (fun ω : Sample b => L (history ω) n) :=
  (measurable_of_countable (fun k : ℕ => Real.log k)).comp (measurable_adder b n)

lemma UniformOpen.congr {S : Set ℝ} {E : Set Trajectory} (he : UniformOpen S E)
    {f g : Trajectory} (hf : f ∈ E) (h : Set.EqOn f g S) : g ∈ E := by
  obtain ⟨δ,hd,hδ⟩ := he f hf
  exact hδ g (fun t ht => by simpa [h ht] using hd)

lemma mainPath_measurable (b n : ℕ) (μ σ : ℝ) {E : Set Trajectory}
    (he : UniformOpen (Set.Icc 0 1) E) :
    MeasurableSet {ω : Sample b | mainPath (history ω) μ σ n ∈ E} := by
  apply finite_observable (slots b n)
  intro x hx y hxy
  apply he.congr hx
  intro t ht
  have hm : ⌊(n:ℝ)*t⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2)
  unfold mainPath
  rw [L_congr_prefix hxy hm]

variable (hb : 0 < b)

/-- A crude deterministic horizon suffices for measurability at finite levels. -/
lemma passage_horizon (U : History b) (y : ℝ) :
    passage U hb y ≤ ⌈Real.exp y⌉₊ := by
  apply (passage_le_iff _ _).mpr
  have h := adder_lower U ⌈Real.exp y⌉₊
  have hh : Real.exp y < (adder U ⌈Real.exp y⌉₊:ℝ) := by
    apply (Nat.le_ceil _).trans_lt
    exact_mod_cast (lt_of_lt_of_le (by
      have := Nat.le_mul_of_pos_left ⌈Real.exp y⌉₊ hb
      omega) h)
  simpa [L] using Real.log_lt_log (Real.exp_pos _) hh

lemma passage_congr_prefix {x y : Sample b} {N : ℕ}
    (he : ∀ p ∈ slots b N, x p = y p) {z : ℝ} (hz : ⌈Real.exp z⌉₊ ≤ N) :
    passage (history x) hb z = passage (history y) hb z := by
  apply le_antisymm
  · rw [passage_le_iff, L_congr_prefix he ((passage_horizon hb _ z).trans hz)]
    exact passage_spec _ _ _
  · rw [passage_le_iff, ← L_congr_prefix he ((passage_horizon hb _ z).trans hz)]
    exact passage_spec _ _ _

@[measurability] lemma measurable_passage (z : ℝ) :
    Measurable (fun ω : Sample b => passage (history ω) hb z) := by
  intro s _
  apply finite_observable (slots b ⌈Real.exp z⌉₊)
  intro x hx y he
  change passage (history y) hb z ∈ s
  rwa [← passage_congr_prefix hb he le_rfl]

lemma arrival_measurable {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (σ : ℝ)
    {E : Set Trajectory} (he : UniformOpen (Set.Icc 0 1) E) :
    MeasurableSet {ω : Sample b | arrival (history ω) hb μ σ a ∈ E} := by
  apply finite_observable (slots b ⌈Real.exp (μ*a)⌉₊)
  intro x hx y hxy
  apply he.congr hx
  intro t ht
  have hm := Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hμ ha) ht.2))
  unfold arrival
  rw [passage_congr_prefix hb hxy hm]

end
end FirstBatch.IV
