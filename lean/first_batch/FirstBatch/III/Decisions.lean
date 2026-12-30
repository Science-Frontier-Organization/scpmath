import FirstBatch.III.Segment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Randomized decision rules and monotone loss

The output at any observation may have an arbitrary Borel probability law on
the real line. Projection onto the known range of the target can only decrease
loss. This permits real-valued expectations without an integrability restriction
on the original randomized output. -/

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace FirstBatch.III

/-- Any nondecreasing loss on nonnegative numbers extends by its value at zero. -/
structure Loss where
  val : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ val x
  mono : Monotone val

instance : CoeFun Loss fun _ => ℝ → ℝ := ⟨Loss.val⟩

namespace Loss

def extend (f : Set.Ici (0:ℝ) → Set.Ici (0:ℝ)) (hf : Monotone f) : Loss where
  val x := (f ⟨max 0 x, le_max_left 0 x⟩).val
  nonneg x := (f ⟨max 0 x, le_max_left 0 x⟩).2
  mono x y h := by
    have hu : (⟨max 0 x, le_max_left 0 x⟩ : Set.Ici (0:ℝ)) ≤
        ⟨max 0 y, le_max_left 0 y⟩ := max_le_max le_rfl h
    exact hf hu

theorem extend_apply (f : Set.Ici (0:ℝ) → Set.Ici (0:ℝ)) (hf : Monotone f)
    (x : ℝ) (hx : 0 ≤ x) : extend f hf x = (f ⟨x,hx⟩).val := by
  exact congrArg (fun z => (f z).val)
    (show (⟨max 0 x,le_max_left 0 x⟩ : Set.Ici (0:ℝ)) = ⟨x,hx⟩ from
      Subtype.ext (max_eq_right hx))

def square : Loss where
  val x := (max 0 x)^2
  nonneg _ := sq_nonneg _
  mono _ _ h := pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) 2

theorem square_apply {x : ℝ} (hx : 0 ≤ x) : square x = x^2 := by
  change (max 0 x)^2 = _
  rw [max_eq_right hx]

def failure (ε : ℝ) : Loss where
  val x := if ε < x then 1 else 0
  nonneg _ := by split <;> norm_num
  mono _ _ _ := by dsimp only; split_ifs <;> linarith

theorem failure_apply (ε z : ℝ) : failure ε z = if ε < z then 1 else 0 := rfl

end Loss

/-- Unrestricted Borel randomization, including continuous output laws. -/
structure Random where
  law : Measure ℝ
  prob : IsProbabilityMeasure law

attribute [instance] Random.prob

namespace Random
variable {X : Type} [Fintype X]

def point (x : ℝ) : Random := ⟨Measure.dirac x, inferInstance⟩
instance : Inhabited Random := ⟨point 0⟩

def push (u : Random) (f : ℝ → ℝ) (hf : Measurable f) : Random :=
  ⟨Measure.map f u.law, isProbabilityMeasure_map hf.aemeasurable⟩

/-- Internal simulation of a finite additional random choice. -/
def blend (p : Law X) (u : X → Random) : Random where
  law := Measure.sum (fun x => ENNReal.ofReal (p x) • (u x).law)
  prob := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), Law.total, ENNReal.ofReal_one]

def avg (u : Random) (f : ℝ → ℝ) := ∫ x, f x ∂u.law

@[simp] theorem avg_const (u : Random) (v : ℝ) : u.avg (fun _ => v) = v := by
  simp [avg]

@[simp] theorem avg_point (z : ℝ) (f : ℝ → ℝ) : (point z).avg f = f z := by
  simp [avg,point]

theorem avg_push (u : Random) (f : ℝ → ℝ) (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (u.push f hf).avg g = u.avg (fun x => g (f x)) :=
  integral_map hf.aemeasurable hg.aestronglyMeasurable

theorem avg_blend (p : Law X) (u : X → Random)
    {f : ℝ → ℝ} (hf : Integrable f (blend p u).law) :
    (blend p u).avg f = p.mean (fun x => (u x).avg f) := by
  unfold avg
  unfold blend at hf ⊢
  dsimp only at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]
  simp only [Law.mean, integral_smul_measure, ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul]

theorem avg_mono (u : Random) {f g : ℝ → ℝ} (hf : Integrable f u.law)
    (hg : Integrable g u.law) (h : ∀ x, f x ≤ g x) : u.avg f ≤ u.avg g :=
  integral_mono hf hg h

theorem avg_nonneg (u : Random) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ u.avg f :=
  integral_nonneg h

theorem bounded (u : Random) {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ)
    (h : ∀ x, |f x| ≤ B) : Integrable f u.law := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x

end Random

/-- Loss after the harmless range projection. `L` is the scale and `B` the output bound. -/
def score (ℓ : Loss) (L B v z : ℝ) := ℓ (L * |intervalClip 0 B z - v|)

theorem score_nonneg (ℓ : Loss) (L B v z : ℝ) : 0 ≤ score ℓ L B v z := ℓ.nonneg _

theorem score_measurable (ℓ : Loss) (L B v : ℝ) : Measurable (score ℓ L B v) :=
  ℓ.mono.measurable.comp
    (continuous_const.mul (((continuous_clip 0 B).sub continuous_const).abs)).measurable

theorem score_bound (ℓ : Loss) (L B v z : ℝ) :
    score ℓ L B v z ≤ ℓ (|L| * (|B| + |v|)) := by
  apply ℓ.mono
  apply mul_le_mul (le_abs_self _) _ (abs_nonneg _) (abs_nonneg _)
  have h : |intervalClip 0 B z| ≤ |B| := by
    rw [abs_of_nonneg (show 0 ≤ intervalClip 0 B z from le_max_left ..)]
    exact max_le (abs_nonneg B) ((min_le_left B z).trans (le_abs_self B))
  exact (abs_sub _ _).trans (add_le_add h le_rfl)

theorem score_integrable (ℓ : Loss) (L B v : ℝ) (u : Random) :
    Integrable (score ℓ L B v) u.law := by
  apply u.bounded (score_measurable ..) (ℓ (|L| * (|B| + |v|)))
  intro z
  rw [abs_of_nonneg (score_nonneg ..)]
  exact score_bound ..

theorem score_better (ℓ : Loss) {L B v : ℝ} (hL : 0 ≤ L) (hv : v ∈ Set.Icc 0 B) (z : ℝ) :
    score ℓ L B v z ≤ ℓ (L * |z-v|) := by
  have h := clip_lip 0 B z v
  rw [clip_eq hv] at h
  exact ℓ.mono (mul_le_mul_of_nonneg_left h hL)

theorem score_lintegral (ℓ : Loss) {L B v : ℝ} (hL : 0 ≤ L) (hv : v ∈ Set.Icc 0 B)
    (u : Random) :
    ENNReal.ofReal (u.avg (score ℓ L B v)) ≤
      ∫⁻ z, ENNReal.ofReal (ℓ (L * |z-v|)) ∂u.law := by
  unfold Random.avg
  rw [ofReal_integral_eq_lintegral_ofReal (score_integrable ..)
    (Filter.Eventually.of_forall (fun x => score_nonneg ℓ L B v x))]
  exact lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (score_better ℓ hL hv z))

end FirstBatch.III
