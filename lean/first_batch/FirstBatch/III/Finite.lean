import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite experiments and couplings

All masses are real. A law is a point of the closed simplex, including its boundary.
No positivity assumption on individual cells will be used in transport duality. -/

noncomputable section
open Finset
namespace FirstBatch.III

abbrev Prob := Set.Icc (0 : ℝ) 1

/-- Probability mass functions on finite alphabets. -/
def Law (X : Type) [Fintype X] := ↥(stdSimplex ℝ X)

namespace Law

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

instance : CoeFun (Law X) fun _ => X → ℝ := ⟨fun p => p.1⟩
instance : TopologicalSpace (Law X) := inferInstanceAs (TopologicalSpace ↥(stdSimplex ℝ X))
instance : CompactSpace (Law X) := inferInstanceAs (CompactSpace ↥(stdSimplex ℝ X))

def ofFun (w : X → ℝ) (h : ∀ x, 0 ≤ w x) (t : ∑ x, w x = 1) : Law X := ⟨w, h, t⟩

@[ext] theorem ext {p q : Law X} (h : ∀ x, p x = q x) : p = q :=
  Subtype.ext (funext h)

theorem nonneg (p : Law X) (x : X) : 0 ≤ p x := p.2.1 x

@[simp] theorem total (p : Law X) : ∑ x, p x = 1 := p.2.2

theorem le_one (p : Law X) (x : X) : p x ≤ 1 :=
  (mem_Icc_of_mem_stdSimplex p.2 x).2

theorem some_pos (p : Law X) : ∃ x, 0 < p x := by
  by_contra! hn
  have : ∑ x, p x ≤ 0 := sum_nonpos (fun i _ => hn i)
  norm_num at this

theorem continuous_val : Continuous (fun p : Law X => (p : X → ℝ)) :=
  continuous_subtype_val (p := fun w => w ∈ stdSimplex ℝ X)

@[continuity, fun_prop] theorem continuous_mass (x : X) : Continuous (fun p : Law X => p x) :=
  (continuous_apply x).comp continuous_val

/-- Expectation. -/
def mean (p : Law X) (f : X → ℝ) : ℝ := ∑ x, p x * f x

theorem continuous_mean (f : X → ℝ) : Continuous (fun p : Law X => p.mean f) := by
  unfold mean
  exact continuous_finset_sum _ (fun i _ => (continuous_mass i).mul continuous_const)

theorem mean_mono {f g : X → ℝ} (p : Law X) (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem mean_mono_on {f g : X → ℝ} (p : Law X) (h : ∀ x, 0 < p x → f x ≤ g x) :
    p.mean f ≤ p.mean g := by
  refine sum_le_sum fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h i hp) hp.le

@[simp] theorem mean_const (p : Law X) (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, total, one_mul]

theorem mean_add (p : Law X) (f g : X → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (p : Law X) (f g : X → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (p : Law X) (a : ℝ) (f : X → ℝ) :
    p.mean (fun x => a * f x) = a * p.mean f := by
  simp only [mean, mul_sum, mul_left_comm a]

theorem mean_nonneg (p : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.mean f :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (h i)

theorem mean_le (p : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.mean f ≤ a :=
  (p.mean_mono (g := fun _ => a) h).trans_eq (p.mean_const a)

theorem mean_congr (p : Law X) {f g : X → ℝ} (h : ∀ x, 0 < p x → f x = g x) :
    p.mean f = p.mean g :=
  le_antisymm (p.mean_mono_on fun i hi => (h i hi).le)
    (p.mean_mono_on fun i hi => (h i hi).ge)

theorem ext_mean {p q : Law X} (h : ∀ f, p.mean f = q.mean f) : p = q := by
  classical
  ext x
  simpa [mean] using h (fun i => if i = x then 1 else 0)

/-- Pushforward, including zero-probability cells. -/
def map (p : Law X) (f : X → Y) : Law Y := by
  classical
  refine ofFun (fun y => ∑ x, if f x = y then p x else 0) ?_ ?_
  · exact fun y => sum_nonneg fun x _ => by split <;> simp [p.nonneg]
  · rw [sum_comm]
    simp

theorem map_apply [e : DecidableEq Y] (p : Law X) (f : X → Y) (y : Y) :
    p.map f y = ∑ x, if f x = y then p x else 0 := by
  rw [Subsingleton.elim e (Classical.typeDecidableEq Y)]
  rfl

@[simp] theorem mean_map (p : Law X) (f : X → Y) (g : Y → ℝ) :
    (p.map f).mean g = p.mean (fun x => g (f x)) := by
  classical
  simp only [mean, map_apply, sum_mul]
  rw [sum_comm]
  simp

theorem map_pos (p : Law X) (f : X → Y) (x : X) (hx : 0 < p x) :
    0 < p.map f (f x) := by
  classical
  rw [map_apply]
  exact sum_pos' (fun i _ => by split <;> simp [p.nonneg])
    ⟨x, mem_univ x, by simpa using hx⟩

theorem mem_range_of_map_pos (p : Law X) {f : X → Y} {y : Y} (hy : 0 < p.map f y) :
    ∃ x, f x = y := by
  classical
  by_contra! h
  simp [map_apply, h] at hy

@[simp] theorem map_id (p : Law X) : p.map id = p := by
  apply ext_mean
  simp

theorem map_map (p : Law X) (f : X → Y) (g : Y → Z) :
    (p.map f).map g = p.map (fun x => g (f x)) := by
  apply ext_mean
  simp

theorem map_equiv (p : Law X) (e : X ≃ Y) (y : Y) : p.map e y = p (e.symm y) := by
  classical
  simp [map_apply, Equiv.apply_eq_iff_eq_symm_apply]

theorem continuous_map (f : X → Y) :
    Continuous (fun p : Law X => (p.map f : Y → ℝ)) := by
  classical
  apply continuous_pi
  intro y
  simp only [map_apply]
  exact continuous_finset_sum _ fun i _ => by
    by_cases hi : f i = y
    · simpa only [if_pos hi] using continuous_mass (X := X) i
    · simp only [if_neg hi]
      exact continuous_const

def point (x : X) : Law X := by
  classical
  exact ⟨_, ite_eq_mem_stdSimplex ℝ x⟩

@[simp] theorem mean_point (x : X) (g : X → ℝ) : (point x).mean g = g x := by
  classical
  change ∑ i, (if x = i then (1 : ℝ) else 0) * g i = _
  simp

theorem point_apply [e : DecidableEq X] (x y : X) :
    point x y = if x = y then 1 else 0 := by
  rw [Subsingleton.elim e (Classical.typeDecidableEq X)]
  rfl

@[simp] theorem map_point (x : X) (f : X → Y) :
    (point x).map f = point (f x) := by
  apply ext_mean
  simp

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X := by
  refine ofFun (fun _ => (Fintype.card X : ℝ)⁻¹) (fun _ => by positivity) ?_
  have hx : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [hx]

@[simp] theorem uniform_apply [Nonempty X] (x : X) :
    uniform X x = (Fintype.card X : ℝ)⁻¹ := rfl

theorem mean_uniform [Nonempty X] (f : X → ℝ) :
    (uniform X).mean f = (∑ x, f x) / Fintype.card X := by
  simp only [mean, uniform_apply, ← mul_sum, div_eq_inv_mul]

/-- Convex combination with second weight `t`. -/
def mix (p q : Law X) (t : Prob) : Law X :=
  ofFun (fun x => (1 - t.val) * p x + t.val * q x)
    (fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (p.nonneg x))
      (mul_nonneg t.2.1 (q.nonneg x))) (by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, total, total]
        ring)

theorem mix_apply (p q : Law X) (t : Prob) (x : X) :
    p.mix q t x = (1 - t.val) * p x + t.val * q x := rfl

theorem mean_mix (p q : Law X) (t : Prob) (f : X → ℝ) :
    (p.mix q t).mean f = (1 - t.val) * p.mean f + t.val * q.mean f := by
  simp only [mean, mix_apply, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem map_mix (p q : Law X) (t : Prob) (f : X → Y) :
    (p.mix q t).map f = (p.map f).mix (q.map f) t := by
  apply ext_mean
  simp [mean_mix]

@[simp] theorem mix_self (p : Law X) (t : Prob) : p.mix p t = p := by
  ext x
  rw [mix_apply]
  ring

@[simp] theorem mix_zero (p q : Law X) : p.mix q 0 = p := by
  ext x
  simp [mix_apply]

@[simp] theorem mix_one (p q : Law X) : p.mix q 1 = q := by
  ext x
  simp [mix_apply]

def prod (p : Law X) (q : Law Y) : Law (X × Y) :=
  ofFun (fun z => p z.1 * q z.2) (fun z => mul_nonneg (p.nonneg _) (q.nonneg _)) (by
    simp [Fintype.sum_prod_type, ← mul_sum])

theorem mean_prod (p : Law X) (q : Law Y) (f : X × Y → ℝ) :
    (p.prod q).mean f = p.mean (fun x => q.mean (fun y => f (x,y))) := by
  change (∑ z : X × Y, p z.1 * q z.2 * f z) = _
  simp [mean, Fintype.sum_prod_type, mul_assoc, mul_sum]

@[simp] theorem map_fst_prod (p : Law X) (q : Law Y) : (p.prod q).map Prod.fst = p := by
  apply ext_mean
  simp [mean_prod]

@[simp] theorem map_snd_prod (p : Law X) (q : Law Y) : (p.prod q).map Prod.snd = q := by
  apply ext_mean
  simp [mean_prod]

end Law
end FirstBatch.III
