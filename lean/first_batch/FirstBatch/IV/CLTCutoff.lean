import FirstBatch.IV.CLTWindows
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # IV §4.2. Finite unions of open boxes using smooth product cutoffs -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

structure Cutoff (g : Vector d → ℝ) : Prop where
  cont : Continuous g
  range : ∀ y, g y ∈ Set.Icc (0:ℝ) 1

variable {g h : Vector d → ℝ} {f : Fin d → ℝ → ℝ}

lemma Cutoff.mul (a : Cutoff g) (b : Cutoff h) : Cutoff (fun y => g y * h y) :=
  ⟨a.cont.mul b.cont,fun y => ⟨mul_nonneg (a.range y).1 (b.range y).1,
    mul_le_one₀ (a.range y).2 (b.range y).1 (b.range y).2⟩⟩

lemma Cutoff.join (a : Cutoff g) (b : Cutoff h) :
    Cutoff (fun y => g y + h y - g y * h y) := by
  refine ⟨(a.cont.add b.cont).sub (a.cont.mul b.cont),fun y => ?_⟩
  have ⟨h₁,h₂⟩ := a.range y
  have ⟨h₃,h₄⟩ := b.range y
  constructor <;> nlinarith

lemma tensor_cutoff (hf : ∀ i, Test (f i)) : Cutoff (tensor f) := by
  refine ⟨continuous_finset_prod _ fun i _ =>
    (hf i).smooth.continuous.comp (continuous_apply _),fun y => ?_⟩
  exact ⟨prod_nonneg (fun i _ => ((hf i).range (y i)).1),
    prod_le_one (fun i _ => ((hf i).range (y i)).1) (fun i _ => ((hf i).range (y i)).2)⟩

lemma local_tensor {E : Set (Vector d)} (he : IsOpen E) (x : E) :
    ∃ (U : Set (Vector d)) (g : Fin d → ℝ → ℝ), IsOpen U ∧ x.val ∈ U ∧
      (∀ i, Test (g i)) ∧ (∀ y ∈ U, tensor g y = 1) ∧ (∀ y ∉ E, tensor g y = 0) := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp he _ x.property
  let b (i : Fin d) : ContDiffBump (x.val i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨Metric.ball x.val (r/2),fun i => b i,Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr),?_,?_,?_⟩
  · intro i
    exact ⟨(b i).contDiff,(b i).hasCompactSupport,fun _ => ⟨(b i).nonneg,(b i).le_one⟩⟩
  · intro y hy
    have h := (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp hy)
    exact prod_eq_one fun i _ => (b i).one_of_mem_closedBall (Metric.mem_closedBall.mpr (h i).le)
  · intro y hy
    have h : ¬ ∀ i, dist (y i) (x.val i) < r :=
      fun q => hy (hb (Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr q)))
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) ((b i).zero_of_le_dist (le_of_not_gt hi))

def Observed (P : ℕ → FiniteLaw Config) (X : ℕ → Config → Vector d)
    (Q : Measure Ω) (Y : Ω → Vector d) (g : Vector d → ℝ) : Prop :=
  Tendsto (fun i => (P i).avg fun S => g (X i S)) atTop (𝓝 (∫ ω, g (Y ω) ∂Q))

def TensorObserved (P : ℕ → FiniteLaw Config) (X : ℕ → Config → Vector d)
    (Q : Measure Ω) (Y : Ω → Vector d) (g : Vector d → ℝ) : Prop :=
  Observed P X Q Y g ∧
    ∀ f : Fin d → ℝ → ℝ, (∀ i, Test (f i)) →
      Observed P X Q Y (fun y => g y * tensor f y)

variable {P : ℕ → FiniteLaw Config} {X : ℕ → Config → Vector d}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → Vector d}

lemma Cutoff.integrable (a : Cutoff g) (hy : Measurable Y) :
    Integrable (fun ω => g (Y ω)) Q :=
  (integrable_const (1:ℝ)).mono' (a.cont.measurable.comp hy).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (a.range _).1]
      exact (a.range _).2)

lemma Observed.linear {k : Vector d → ℝ} (hy : Measurable Y)
    (a : Cutoff g) (b : Cutoff h) (c : Cutoff k)
    (p : Observed P X Q Y g) (q : Observed P X Q Y h) (r : Observed P X Q Y k) :
    Observed P X Q Y (fun y => g y + h y - k y) := by
  have hi : Integrable (fun ω => g (Y ω) + h (Y ω)) Q :=
    (a.integrable hy).add (b.integrable hy)
  unfold Observed at *
  simp only [FiniteLaw.avg_sub,FiniteLaw.avg_add,integral_sub hi (c.integrable hy),
    integral_add (a.integrable hy) (b.integrable hy)]
  exact (p.add q).sub r

lemma TensorObserved.join
    (hy : Measurable Y)
    (ht : ∀ u : Fin d → ℝ → ℝ, (∀ i, Test (u i)) → Observed P X Q Y (tensor u))
    (a : Cutoff g) (p : TensorObserved P X Q Y g) (hf : ∀ i, Test (f i)) :
    TensorObserved P X Q Y (fun y => g y + tensor f y - g y * tensor f y) := by
  have b := tensor_cutoff hf
  refine ⟨Observed.linear hy a b (a.mul b) p.1 (ht f hf) (p.2 f hf),?_⟩
  intro u hu
  let v := fun i z => f i z * u i z
  have hv (i : Fin d) : Test (v i) := (hf i).mul (hu i)
  have eq : (fun y => (g y + tensor f y - g y * tensor f y) * tensor u y) =
      fun y => g y * tensor u y + tensor v y - g y * tensor v y := by
    funext y
    simp only [tensor,v,Finset.prod_mul_distrib]
    ring
  rw [eq]
  exact Observed.linear hy (a.mul (tensor_cutoff hu)) (tensor_cutoff hv)
    (a.mul (tensor_cutoff hv)) (p.2 u hu) (ht v hv) (p.2 v hv)

lemma union_cutoff {ι : Type*} {E : Set (Vector d)}
    (hy : Measurable Y)
    (ht : ∀ u : Fin d → ℝ → ℝ, (∀ i, Test (u i)) → Observed P X Q Y (tensor u))
    (U : ι → Set (Vector d)) (b : ι → Fin d → ℝ → ℝ)
    (hb : ∀ j i, Test (b j i)) (h₁ : ∀ j y, y ∈ U j → tensor (b j) y = 1)
    (h₀ : ∀ j y, y ∉ E → tensor (b j) y = 0) (I : Finset ι) :
    ∃ g : Vector d → ℝ, Cutoff g ∧ TensorObserved P X Q Y g ∧
      (∀ j ∈ I, ∀ y ∈ U j, g y = 1) ∧ (∀ y ∉ E, g y = 0) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨continuous_const,fun _ => by simp⟩,?_,by simp,by simp⟩
    constructor
    · simp [Observed]
    · intro u _
      simp [Observed]
  | @insert j I hj ih =>
    obtain ⟨g,a,p,hg,hz⟩ := ih
    refine ⟨_,a.join (tensor_cutoff (hb j)),p.join hy ht a (hb j),?_,?_⟩
    · intro i hi y hu
      rcases mem_insert.mp hi with rfl|hi
      · rw [h₁ _ y hu]
        ring
      · rw [hg i hi y hu]
        ring
    · intro y he
      simp [hz y he,h₀ j y he]


end
end FirstBatch.IV.Grid
