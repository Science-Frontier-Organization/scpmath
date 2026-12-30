import FirstBatch.II.Independent
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compression of probability spaces along finite observations -/

namespace FirstBatch.II
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {I J K : Type} {P : Measure Ω} {Q : Measure Γ}

def Observable (f : Ω → I) := ∀ i, MeasurableSet {ω | f ω = i}

lemma Observable.pair {f : Ω → I} {g : Ω → J} (hf : Observable f) (hg : Observable g) :
    Observable (fun ω => (f ω,g ω)) := by
  rintro ⟨i,j⟩
  simpa only [Prod.mk.injEq] using (hf i).inter (hg j)

lemma Observable.comp {f : Ω → I} {g : Γ → Ω} (hf : Observable f) (hg : Measurable g) :
    Observable (fun z => f (g z)) := fun i => (hf i).preimage hg

lemma Observable.pi [Finite J] {f : Ω → J → I}
    (hf : ∀ j, Observable (fun ω => f ω j)) : Observable f := by
  intro u
  have h : {ω | f ω = u} = ⋂ j, {ω | f ω j = u j} := by
    ext ω
    simp [funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun j => hf j _

lemma Observable.full [MeasurableSingletonClass Ω] [Finite Ω] (f : Ω → I) :
    Observable f := fun _ => (Set.toFinite _).measurableSet

namespace Law

variable [Fintype I] [Fintype J]

theorem integral_observable (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → I}
    (hf : Observable f) (g : I → ℝ) :
    (∫ ω, g (f ω) ∂P) = ∑ i, P.real {ω | f ω = i} * g i := by
  let u := fun i => {ω | f ω = i}.indicator (fun _ => g i)
  have h : (fun ω => g (f ω)) = (fun ω => ∑ i, u i ω) := by
    funext ω
    simp [u,Set.indicator]
  rw [h,integral_finset_sum univ (f := u) (fun i _ =>
    (integrable_const _).indicator (hf i))]
  exact sum_congr rfl fun i _ => integral_indicator_const (g i) (hf i)

def collapse (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → I}
    (hf : Observable f) : Law I where
  p i := P.real {ω | f ω = i}
  nonneg _ := ENNReal.toReal_nonneg
  mass := by
    have h := integral_observable P hf (fun _ => 1)
    simpa using h.symm

theorem collapse_mean (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → I}
    (hf : Observable f) (g : I → ℝ) :
    (collapse P hf).mean g = ∫ ω, g (f ω) ∂P :=
  (integral_observable P hf g).symm

theorem collapse_product (P : Measure Ω) (Q : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → I} {g : Γ → J} (hf : Observable f) (hg : Observable g) (u : I → J → ℝ) :
    (collapse P hf).mean (fun i => (collapse Q hg).mean (u i)) =
      ∫ z : Ω × Γ, u (f z.1) (g z.2) ∂P.prod Q := by
  have h : Observable (fun z : Ω × Γ => (f z.1,g z.2)) :=
    (hf.comp measurable_fst).pair (hg.comp measurable_snd)
  rw [integral_observable (P.prod Q) h (fun i => u i.1 i.2),Fintype.sum_prod_type]
  unfold mean
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : {z : Ω × Γ | (f z.1,g z.2) = (i,j)} =
      {ω | f ω = i} ×ˢ {γ | g γ = j} := by ext; simp
  rw [he,measureReal_prod_prod,mul_assoc]
  rfl

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def discrete (μ : Law I) : Measure I :=
  Measure.sum fun i => ENNReal.ofReal (μ.p i) • Measure.dirac i

instance discrete_prob (μ : Law I) : IsProbabilityMeasure μ.discrete := by
  constructor
  rw [discrete,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => μ.nonneg i),μ.mass,ENNReal.ofReal_one]

lemma discrete_single (μ : Law I) (i : I) : μ.discrete.real {i} = μ.p i := by
  rw [Measure.real_def,discrete,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,ENNReal.toReal_ofReal (μ.nonneg i)]

lemma discrete_collapse (μ : Law I) :
    collapse μ.discrete (Observable.full id) = μ := by
  have hp : (collapse μ.discrete (Observable.full id)).p = μ.p := by
    funext i
    exact μ.discrete_single i
  have he : ∀ a b : Law I, a.p = b.p → a = b := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
    cases show a = b from h
    rfl
  exact he _ _ hp

end Law

end
end FirstBatch.II
