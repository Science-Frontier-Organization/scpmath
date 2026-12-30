import FirstBatch.IV.TimeChange
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Right-continuous paths and the Skorokhod open-set criterion

An allowed change of time is an increasing homeomorphism of the real
line fixing 0 and 1. Restricted to the unit interval this gives the usual
J₁ changes of time. Any increasing homeomorphism of the closed interval
extends by the identity off the interval. Only identity time changes are
needed to pass from our stronger uniform-open inequalities.
-/

open Filter Topology MeasureTheory
open scoped Classical

namespace FirstBatch.IV
noncomputable section

def CadlagOnUnit (f : Trajectory) : Prop :=
  (∀ t ∈ Set.Ico (0:ℝ) 1, ContinuousWithinAt f (Set.Ici t) t) ∧
  (∀ t ∈ Set.Ioc (0:ℝ) 1, ∃ z, Tendsto f (𝓝[<] t) (𝓝 z))

def J1Open (E : Set Trajectory) : Prop :=
  ∀ f ∈ E, ∃ δ > 0, ∀ g : Trajectory, ∀ e : ℝ ≃o ℝ,
    e 0 = 0 → e 1 = 1 → NearOn (Set.Icc 0 1) e id δ →
    NearOn (Set.Icc 0 1) (g ∘ e) f δ → g ∈ E

lemma J1Open.uniform {E : Set Trajectory} (h : J1Open E) :
    UniformOpen (Set.Icc 0 1) E := by
  intro f hf
  obtain ⟨δ,hd,hg⟩ := h _ hf
  exact ⟨δ,hd,fun g hgf => hg g (OrderIso.refl ℝ) rfl rfl (fun _ _ => by simpa using hd) hgf⟩

def J1Limit {ι Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    (l : Filter ι) (P : Measure Γ) (X : ι → Γ → Trajectory)
    (Q : Measure Ω) (Y : Ω → Trajectory) : Prop :=
  (∀ᶠ i in l, ∀ᵐ ω ∂P, CadlagOnUnit (X i ω)) ∧
  (∀ᵐ ω ∂Q, CadlagOnUnit (Y ω)) ∧
  (∀ E, J1Open E → Q (Y ⁻¹' E) ≤ liminf (fun i => P (X i ⁻¹' E)) l)

lemma cadlag_of_continuousOn {f : Trajectory} (h : ContinuousOn f (Set.Icc 0 1)) :
    CadlagOnUnit f := by
  constructor
  · intro t ht
    apply (h t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with x hx hx'
    exact ⟨ht.1.trans hx,le_of_lt hx'⟩
  · intro t ht
    refine ⟨f t, (h t ⟨ht.1.le,ht.2⟩).mono_of_mem_nhdsWithin ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with x hx hx'
    exact ⟨le_of_lt hx', (le_of_lt hx).trans ht.2⟩

lemma cadlag_center {f g : Trajectory} (hf : Monotone f)
    (hr : ∀ t ∈ Set.Ico (0:ℝ) 1, ContinuousWithinAt f (Set.Ici t) t)
    (hg : Continuous g) (d : ℝ) : CadlagOnUnit (fun t => (f t - g t) / d) := by
  constructor
  · intro t ht
    exact ((hr t ht).sub hg.continuousWithinAt).div_const d
  · intro t _
    exact ⟨_, ((hf.tendsto_leftLim t).sub
      (hg.tendsto t |>.mono_left nhdsWithin_le_nhds)).div_const d⟩

variable {b : ℕ} (U : History b)

lemma mainPath_cadlag (μ σ : ℝ) (n : ℕ) : CadlagOnUnit (mainPath U μ σ n) := by
  let f := fun t : ℝ => L U ⌊n*t⌋₊
  have hf : Monotone f := fun _ _ h =>
    L_mono U (Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity)))
  apply cadlag_center hf _ (g := fun t => μ * Real.sqrt (n*t)) (by fun_prop)
  intro t ht
  have hh : Continuous (fun x : ℝ => n*x) := by fun_prop
  have he : f =ᶠ[𝓝[≥] t] fun _ => f t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hh.tendsto t).eventually (gt_mem_nhds (Nat.lt_floor_add_one ((n:ℝ)*t))))]
      with x hx hx'
    have hm : (n:ℝ)*t ≤ n*x := mul_le_mul_of_nonneg_left hx (by positivity)
    have h₁ := Nat.floor_mono hm
    have h₂ : ⌊(n:ℝ)*x⌋₊ < ⌊(n:ℝ)*t⌋₊ + 1 := by
      apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) (ht.1.trans hx))).mpr
      simpa using hx'
    exact congrArg (L U) (by omega : ⌊(n:ℝ)*x⌋₊ = ⌊(n:ℝ)*t⌋₊)
  exact tendsto_const_nhds.congr' he.symm

def levelPath (hb : 0 < b) (μ σ y u : ℝ) :=
  ((passage U hb (y*u) : ℝ) - (y*u/μ)^2) /
    (2*σ*μ^(-(5:ℝ)/2)*y^((3:ℝ)/2))

lemma levelPath_cadlag (hb : 0 < b) (μ σ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    CadlagOnUnit (levelPath U hb μ σ y) := by
  let f := fun t : ℝ => (passage U hb (y*t) : ℝ)
  have hf : Monotone f := fun _ _ h =>
    Nat.cast_le.mpr (passage_mono U hb (mul_le_mul_of_nonneg_left h hy))
  apply cadlag_center hf _ (g := fun t => (y*t/μ)^2) (by fun_prop)
  intro t _
  have hh : Continuous (fun x : ℝ => y*x) := by fun_prop
  have he : f =ᶠ[𝓝[≥] t] fun _ => f t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hh.tendsto t).eventually (gt_mem_nhds (passage_spec U hb (y*t))))]
      with x hx hx'
    exact congrArg Nat.cast (passage_right_constant U hb (mul_le_mul_of_nonneg_left hx hy) hx')
  exact tendsto_const_nhds.congr' he.symm

lemma levelPath_eq (hb : 0 < b) {μ σ y : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hy : 0 < y) :
    levelPath U hb μ σ y = arrival U hb μ σ (y/μ) := by
  ext u
  rw [levelPath, arrival_normalization U hb (div_pos hy hμ) hμ hσ,
    mul_div_cancel₀ _ hμ.ne']
  have hp : μ^(-(5:ℝ)/2) = (μ^2 * Real.sqrt μ)⁻¹ := by
    rw [show -(5:ℝ)/2 = -(2 + 1/2) by norm_num, Real.rpow_neg hμ.le,
      Real.rpow_add hμ, ← Real.sqrt_eq_rpow, Real.rpow_two]
  have hq : y^((3:ℝ)/2) = y * Real.sqrt y := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hy,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hp,hq]
  ring

end
end FirstBatch.IV
