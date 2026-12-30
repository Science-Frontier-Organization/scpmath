import FirstBatch.IV.DiscHit
import FirstBatch.IV.CloudHit
import FirstBatch.IV.AllPrefixes

/-! # Equation (5.5) on arbitrary joint realizations of the two processes -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n i j : ℕ} {R : ℝ}

/-- The cutoff in (5.4). -/
def radius (n : ℕ) := Real.log (n+2)^2

def good (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) : Set (Sample b × Ω) :=
  {z | 16*height b ≤ R ∧ z.1 ∈ enough (discHit hb) b n R ∧
    z.2 ∈ enough (cloudHit A b) b n R}

lemma good_iff (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (hR : 16*height b ≤ R) :
    good hb A n R = (Prod.fst ⁻¹' enough (discHit hb) b n R) ∩
      (Prod.snd ⁻¹' enough (cloudHit A b) b n R) := by
  ext z
  simp only [good,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,hR,true_and]

lemma many {hb : 0 < b} {z : Sample b × Ω} (hz : z ∈ good hb A n R) (hi : i ≤ n) :
    R / (16*height b) ≤ (occupied (discHit hb) z.1 (run b i R)).card ∧
    R / (16*height b) ≤ (occupied (cloudHit A b) z.2 (run b i R)).card :=
  ⟨(depth_lower hb hz.1).trans (Nat.cast_le.mpr (hz.2.1 i hi)),
    (depth_lower hb hz.1).trans (Nat.cast_le.mpr (hz.2.2 i hi))⟩

variable [MeasurableSpace Ω] {P : Measure Ω} {T : Measure (Sample b × Ω)}

lemma good_measurable (p : Process P A volume) (hb : 0 < b) (n : ℕ) (R : ℝ) :
    MeasurableSet (good hb A n R) := by
  by_cases hR : 16*height b ≤ R
  · rw [good_iff hb A n hR]
    exact (measurable_fst (enough_measurable (discHit_measurable hb) _ _ _)).inter
      (measurable_snd (enough_measurable (cloudHit_measurable p b) _ _ _))
  · simp [good,hR]

variable [IsProbabilityMeasure P]

lemma failure_prob (p : Process P A volume) (hT : ExactCoupling b P T)
    (hb : 0 < b) (n : ℕ) (R : ℝ) :
    T.real (good hb A n R)ᶜ ≤ 2*((n:ℝ)+1)*Real.exp (-(R/(32*height b))) := by
  letI := hT.1
  by_cases hR : 16*height b ≤ R
  · rw [good_iff hb A n hR,Set.compl_inter,← Set.preimage_compl,← Set.preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [hT.2.1.measureReal_preimage
          (enough_measurable (discHit_measurable hb) b n R).compl.nullMeasurableSet,
        hT.2.2.measureReal_preimage
          (enough_measurable (cloudHit_measurable p b) b n R).compl.nullMeasurableSet]
    have hs := mul_le_mul_of_nonneg_left (depth_decay hb hR)
      (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
    linarith [((discrete_rare hb).failure hb n R).trans hs,
      ((cloud_rare p hb).failure hb n R).trans hs]
  · have hh := height_pos hb
    have hs : R/(32*height b) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he : 1/2 ≤ Real.exp (-(R/(32*height b))) := by
      linarith [Real.add_one_le_exp (-(R/(32*height b)))]
    refine (measureReal_mono (Set.subset_univ _)).trans ?_
    rw [measureReal_def,measure_univ,ENNReal.toReal_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem equation55 (p : Process P A volume) (hT : ExactCoupling b P T)
    (hb : 0 < b) (hn : 0 < n) (R : ℝ) :
    T.real (good hb A n R)ᶜ ≤ 4*(n:ℝ)^2*Real.exp (-(R/(32*height b))) := by
  refine (failure_prob p hT hb n R).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end
end FirstBatch.IV.Windows
