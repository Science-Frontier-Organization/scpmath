import FirstBatch.IV.Slots
import FirstBatch.IV.Sampling
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Transfer of finite slot couplings to the actual pointer probability space -/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace FirstBatch.IV.Slot
noncomputable section

variable {b n : ℕ} {R : ℝ} {P : FiniteLaw (State b)}

def cylinder (n : ℕ) (y : Sample b) :=
  {ω : Sample b | ∀ s ∈ slots b n, ω s = y s}

lemma measure_cylinder (n : ℕ) (y : Sample b) :
    (pointerLaw b).real (cylinder n y) = ∏ s ∈ slots b n, 1/(s.1+1:ℝ) := by
  have he : cylinder n y = Set.pi (slots b n : Set (Index b)) (fun s => {y s}) := by
    ext ω
    simp [cylinder,Set.mem_pi]
  rw [measureReal_def,he,pointer_box,ENNReal.toReal_prod]
  refine prod_congr rfl fun s _ => ?_
  have h : slotMeasure s {y s} = ((s.1:ℝ≥0∞)+1)⁻¹ :=
    (pointer_projection s {y s}).symm.trans (pointer_uniform s (y s))
  rw [h,ENNReal.toReal_inv,ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

lemma cylinder_law (h : Coupled b n R P) (y : Sample b) :
    P.avg (fun x => if target x ∈ cylinder n y then 1 else 0) =
      (pointerLaw b).real (cylinder n y) := by
  have he (x : State b) (hx : x ∈ P.atoms) :
      (if target x ∈ cylinder n y then (1:ℝ) else 0) =
        ∏ s ∈ slots b n, if pick (x s) = (y s).val then (1:ℝ) else 0 := by
    have hv : valid n R x := h.support x hx
    by_cases hh : target x ∈ cylinder n y
    · rw [if_pos hh]
      symm
      refine prod_eq_one fun s hs => if_pos ?_
      rw [← hv.target_eq hs,hh s hs]
    · rw [if_neg hh]
      change ¬ ∀ s ∈ slots b n, target x s = y s at hh
      push_neg at hh
      obtain ⟨s,hs,hn⟩ := hh
      exact (prod_eq_zero hs (if_neg (show pick (x s) ≠ (y s).val from
        fun h' => hn (Fin.ext ((hv.target_eq hs).trans h'))))).symm
  rw [P.avg_congr he,h.factor (fun s z => if pick z = (y s).val then 1 else 0),
    measure_cylinder]
  exact prod_congr rfl fun s _ => slot_uniform R s (y s)

abbrev Prefix (b n : ℕ) := (s : slots b n) → Fin (s.val.1+1)

def take (n : ℕ) (ω : Sample b) : Prefix b n := fun s => ω s.val
def extend (z : Prefix b n) : Sample b := fun s => if hs : s ∈ slots b n then z ⟨s,hs⟩ else 0

lemma extend_apply (z : Prefix b n) (s : Index b) (hs : s ∈ slots b n) :
    extend z s = z ⟨s,hs⟩ := by rw [extend,dif_pos hs]

lemma cylinder_iff (ω : Sample b) (z : Prefix b n) :
    ω ∈ cylinder n (extend z) ↔ take n ω = z := by
  constructor
  · intro h
    exact funext fun s => (h s s.property).trans (extend_apply z _ s.property)
  · intro h s hs
    rw [extend_apply _ _ hs]
    exact congrFun h ⟨s,hs⟩

lemma measurable_cylinder (n : ℕ) (y : Sample b) : MeasurableSet (cylinder n y) := by
  apply finite_observable (slots b n)
  intro ω hω ω' he s hs
  exact (he s hs).symm.trans (hω s hs)

/-- All observations depending on the first `n` rows have their original
integrals. This includes arbitrary nonlinear functions of the prefix. -/
theorem pointer_integral (h : Coupled b n R P) (f : Sample b → ℝ)
    (hf : ∀ x y : Sample b, (∀ s ∈ slots b n, x s = y s) → f x = f y) :
    P.avg (fun x => f (target x)) = ∫ ω, f ω ∂pointerLaw b := by
  let t (z : Prefix b n) := cylinder n (extend z)
  let F (z : Prefix b n) (ω : Sample b) := (t z).indicator (fun _ => f (extend z)) ω
  have he (ω : Sample b) : f ω = ∑ z : Prefix b n, F z ω := by
    have hu : f ω = f (extend (take n ω)) := hf _ _ ((cylinder_iff _ _).mpr rfl)
    simp only [F,t,Set.indicator,cylinder_iff]
    simpa using hu
  have hm (z : Prefix b n) : MeasurableSet (t z) := measurable_cylinder _ _
  have hi (z : Prefix b n) : Integrable (F z) (pointerLaw b) :=
    (integrable_const _).indicator (hm z)
  have h₁ (z : Prefix b n) : P.avg (fun x => F z (target x)) =
      ∫ ω, F z ω ∂pointerLaw b := by
    have h₂ (x) : F z (target x) =
        (if target x ∈ t z then 1 else 0) * f (extend z) := by
      by_cases hx : target x ∈ t z <;> simp [F,hx]
    simp_rw [h₂]
    rw [FiniteLaw.avg_mul_const,cylinder_law h (extend z)]
    unfold F
    rw [integral_indicator (hm z),setIntegral_const]
    rfl
  rw [show f = fun ω => ∑ z : Prefix b n, F z ω from funext he,
    FiniteLaw.avg_sum P _ (fun z x => F z (target x)),
    integral_finset_sum _ (fun z _ => hi z)]
  exact sum_congr rfl fun z _ => h₁ z

end
end FirstBatch.IV.Slot
