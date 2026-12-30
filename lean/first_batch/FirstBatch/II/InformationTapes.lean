import FirstBatch.II.InformationJensen

/-!
# Conditioning on the original public tape

The public seed S is left unchanged. For each s and each input z we take the
law of the message under Alice's independent private seed T. Bayes' formula
on this channel gives the conditional distribution for the original tape
experiment, as witnessed on every public event by `posterior_event`.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : S → T → Bits k → Bits b} {D : S → Bits b → Bits k} {ε : ℝ}

def Visible (A : S → T → Bits k → Bits b) :=
  ∀ z, Observable (fun w : S × T => A w.1 w.2 z)

def channel (Q : Measure T) [IsProbabilityMeasure Q] (A : S → T → Bits k → Bits b)
    (ha : Visible A) : S → Channel k b :=
  fun s z => Law.collapse Q ((ha z).comp (measurable_prodMk_left (x := s)))

theorem channel_apply (Q : Measure T) [IsProbabilityMeasure Q] (ha : Visible A)
    (s : S) (z : Bits k) (m : Bits b) :
    (channel Q A ha s z).p m = Q.real {t | A s t z = m} := rfl

theorem channel_regular (Q : Measure T) [IsProbabilityMeasure Q] (ha : Visible A) :
    Regular (channel Q A ha) := by
  intro z m
  exact (measurable_measure_prodMk_left (ν := Q) (ha z m)).ennreal_toReal

/-- For any public event E and any (z,m), integrating the posterior times
the message probability gives exactly the probability of E, Z=z and M=m
in the experiment with independent uniform input and product tapes. -/
theorem posterior_event (P : Measure S) (Q : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ha : Visible A)
    (E : Set S) (hE : MeasurableSet E) (z : Bits k) (m : Bits b) :
    let a := channel Q A ha
    MeasurableSet {w : S × T | w.1 ∈ E ∧ A w.1 w.2 z = m} ∧
    (∫ s in E, (sent (a s)).p m * (posterior (a s) m).p z ∂P) =
      (fair k).p z * (P.prod Q).real {w | w.1 ∈ E ∧ A w.1 w.2 z = m} := by
  intro a
  let B := {w : S × T | A w.1 w.2 z = m}
  have hB : MeasurableSet B := ha z m
  refine ⟨(hE.preimage measurable_fst).inter hB,?_⟩
  let f := B.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (P.prod Q) := (integrable_const _).indicator hB
  have eq := setIntegral_prod f (s := E) (t := Set.univ) hi.integrableOn
  have hs (s : S) : (∫ t in Set.univ, f (s,t) ∂Q) = (a s z).p m := by
    rw [setIntegral_univ]
    exact integral_indicator_one (hB.preimage (measurable_prodMk_left (x := s)))
  simp only [hs] at eq
  unfold f at eq
  rw [setIntegral_indicator hB,setIntegral_const,smul_eq_mul,mul_one] at eq
  have he : (E ×ˢ (Set.univ : Set T)) ∩ B = {w | w.1 ∈ E ∧ A w.1 w.2 z = m} := by
    ext w
    simp [B]
  rw [he] at eq
  simp only [bayes]
  rw [integral_const_mul,eq]

/-- Marginalizing the previous identity produces the actual message law
on every event in the public seed. -/
theorem message_event (P : Measure S) (Q : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ha : Visible A)
    (E : Set S) (hE : MeasurableSet E) (m : Bits b) :
    (∫ s in E, (sent (channel Q A ha s)).p m ∂P) =
      (fair k).mean (fun z => (P.prod Q).real {w | w.1 ∈ E ∧ A w.1 w.2 z = m}) := by
  let a := channel Q A ha
  let f := fun z s => (sent (a s)).p m * (posterior (a s) m).p z
  have hi (z) (_ : z ∈ (univ : Finset (Bits k))) : Integrable (f z) (P.restrict E) := by
    have hr : Regular a := channel_regular Q ha
    have hg : Integrable (f z) P :=
      bounded_integrable ((hr.msg m).mul (hr.post m z)) (B := 1)
        (fun s => ⟨mul_nonneg ((sent (a s)).nonneg m) ((posterior (a s) m).nonneg z),
          mul_le_one₀ ((sent (a s)).prob_le m) ((posterior (a s) m).nonneg z)
            ((posterior (a s) m).prob_le z)⟩)
    exact hg.restrict
  have e (s) : (sent (a s)).p m = ∑ z, f z s := by
    simp only [f,← mul_sum,Law.mass,mul_one]
  change (∫ s in E, (sent (a s)).p m ∂P) = _
  simp only [e]
  rw [integral_finset_sum univ hi]
  exact sum_congr rfl fun z _ => (posterior_event P Q ha E hE z m).2

theorem integrable_observable (P : Measure S) [IsFiniteMeasure P] {f : S → X}
    (hf : Observable f) (g : X → ℝ) : Integrable (fun s => g (f s)) P := by
  let u := fun x => {s | f s = x}.indicator (fun _ => g x)
  have h : (fun s => g (f s)) = fun s => ∑ x, u x s := by
    funext s
    simp [u,Set.indicator]
  rw [h]
  exact integrable_finset_sum univ (f := u) (fun x _ =>
    (integrable_const _).indicator (hf x))

/-- The stochastic channel has the same error as the original protocol
separately for every input and every query. -/
theorem channel_risk (P : Measure S) (Q : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ha : Visible A)
    (hd : ∀ m j, Observable (fun s => D s m j)) (z : Bits k) (j : Fin k) :
    let a := channel Q A ha
    Integrable (fun s => risk (a s) (deterministic (D s)) z j) P ∧
    (∫ s, risk (a s) (deterministic (D s)) z j ∂P) =
      ∫ w : S × T, err (D w.1 (A w.1 w.2 z) j) (z j) ∂P.prod Q := by
  have hD : Observable D := Observable.pi fun m => Observable.pi (hd m)
  let f := fun w : S × T => err (D w.1 (A w.1 w.2 z) j) (z j)
  have hi : Integrable f (P.prod Q) := integrable_observable (P.prod Q)
    ((ha z).pair (hD.comp measurable_fst)) (fun u => err (u.2 u.1 j) (z j))
  simp only [risk_deterministic,channel,Law.collapse_mean]
  exact ⟨hi.integral_prod_left,(integral_prod f hi).symm⟩

/-- The page-5 chain for a specified encoder, with precisely its own tapes. -/
theorem original_information (ha : Visible A) (hd : ∀ m j, Observable (fun s => D s m j))
    (he : ε < 1/2)
    (h : ∀ z j, (∫ w : S × T, err (D w.1 (A w.1 w.2 z) j) (z j) ∂P.prod Q) ≤ ε) :
    Bounds P (channel Q A ha) ε := by
  apply (channel_regular Q ha).information_bound (d := fun s => deterministic (D s)) _ he
  intro z j
  have hs := channel_risk P Q ha hd z j
  exact ⟨hs.1,hs.2.trans_le (h z j)⟩

end
end FirstBatch.II.Information
