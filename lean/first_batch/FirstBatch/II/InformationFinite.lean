import FirstBatch.II.InformationTapes

/-! # The same chain for a finite public seed with arbitrary real masses -/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory

def finiteInfo (p : Law X) (a : X → Channel k b) :=
  (k:ℝ) - p.mean (fun s => after (a s))

theorem finite_information (p : Law X) (a : X → Channel k b) (d : X → Decoder k b)
    {ε : ℝ} (he : ε < 1/2)
    (h : ∀ z j, p.mean (fun s => risk (a s) (d s) z j) ≤ ε) :
    (∀ j, p.mean (fun s => bestError (a s) j) ≤ ε) ∧
    (∀ j, p.mean (fun s => afterBit (a s) j) ≤ h₂ ε) ∧
    finiteInfo p a = p.mean (fun s => H (sent (a s))) - p.mean (fun s => encoding (a s)) ∧
    rate ε * k ≤ (k:ℝ) - ∑ j, p.mean (fun s => afterBit (a s) j) ∧
    (k:ℝ) - ∑ j, p.mean (fun s => afterBit (a s) j) ≤ finiteInfo p a ∧
    finiteInfo p a ≤ b := by
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have mean (f : X → ℝ) : (∫ s, f s ∂p.discrete) = p.mean f := by
    have eq := Law.collapse_mean p.discrete (Observable.full id) f
    rw [Law.discrete_collapse] at eq
    exact eq.symm
  have ha : Regular a := fun _ _ _ _ => MeasurableSpace.measurableSet_top
  have ok : Accurate p.discrete a d ε := by
    intro z j
    exact ⟨integrable_observable p.discrete (Observable.full id)
      (fun s => risk (a s) (d s) z j), (mean _).trans_le (h z j)⟩
  have hh := ha.information_bound ok he
  have hm : mutualInfo p.discrete a = finiteInfo p a := by
    rw [mutualInfo,uniform_given_seed,givenMessage,mean]
    rfl
  have left := hh.chain.1
  have middle := hh.chain.2.1
  have right := hh.chain.2.2.1.trans hh.chain.2.2.2
  have identity := hh.identity
  simp only [bitGivenMessage,messageGivenSeed,messageGivenInput,hm,mean] at left middle right identity
  refine ⟨?_,?_,identity,left,middle,right⟩
  · intro j
    simpa only [errorGivenMessage,mean] using hh.optimum j
  · intro j
    simpa only [bitGivenMessage,mean] using hh.bit_bound j

end
end FirstBatch.II.Information
