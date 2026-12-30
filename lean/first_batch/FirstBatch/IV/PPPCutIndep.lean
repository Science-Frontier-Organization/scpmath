import FirstBatch.IV.PPPCutGeometry
import Mathlib.Probability.Integration

/-! # Occupation indicators and the crossing count are jointly independent -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t : ℝ} {k : Index} {N : ℕ}

def recordValue {k : Index} : Option (Side k) → ℕ → ℕ
  | none => id
  | some _ => flag

def record (A : ℕ → Ω → Cloud) (N : ℕ) (s u t : ℝ) (k : Index) (i : Option (Side k)) (ω : Ω) :=
  recordValue i (countIn (region s u t k i) (A N ω))

omit [MeasurableSpace Ω] in
lemma record_sum (A : ℕ → Ω → Cloud) (N : ℕ) (s u t : ℝ) (k : Index) :
    (∑ i ∈ (univ : Finset (Side k)).image some, record A N s u t k i) =
      fun ω => Aij u (A N ω) k.1 k.2 := by
  rw [sum_image (fun _ _ _ _ => Option.some.inj)]
  ext ω
  rw [sum_apply]
  exact sum_active ..

variable (h : Process P A ρ) (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t)
  (hn : t < N) (hk : k ∈ bins s u t)
include h h₀ hs ht hn hk

lemma record_measurable (i : Option (Side k)) : Measurable (record A N s u t k i) :=
  (measurable_of_countable (recordValue i)).comp (h.count_measurable
    (region_measurable _ _ _ _ i) (region_subset h₀ hs ht hn hk i))

lemma measured_Aij : Measurable (fun ω => Aij u (A N ω) k.1 k.2) := by
  simp_rw [← sum_active u _ k]
  exact Finset.measurable_sum _ (fun i _ => record_measurable h h₀ hs ht hn hk (some i))

lemma measured_Nij : Measurable (fun ω => Nij s u t (A N ω) k) :=
  record_measurable h h₀ hs ht hn hk none

lemma measured_term : Measurable (fun ω => term s u t (A N ω) k) :=
  ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measured_Nij h h₀ hs ht hn hk)).mul
    ((measurable_of_countable discount).comp (measured_Aij h h₀ hs ht hn hk))

variable [IsProbabilityMeasure P] (hr : Intensity ρ)
include hr

theorem independent_record : iIndepFun (record A N s u t k) P := by
  have hc := h.counts_independent hr (region_measurable s u t k)
    (region_subset h₀ hs ht hn hk) (region_disjoint s u t k)
  exact hc.comp recordValue (fun i => measurable_of_countable _)

theorem independent_tiles :
    iIndepFun (fun i : Side k => fun ω => active (A N ω) (start u k i)) P :=
  (independent_record h h₀ hs ht hn hk hr).precomp (g := some) (fun _ _ => Option.some.inj)

theorem independent_box :
    IndepFun (fun ω => Nij s u t (A N ω) k) (fun ω => Aij u (A N ω) k.1 k.2) P := by
  have he : (none : Option (Side k)) ∉ (univ : Finset (Side k)).image some := by simp
  have g := (independent_record h h₀ hs ht hn hk hr).indepFun_finset_sum_of_not_mem
    (record_measurable h h₀ hs ht hn hk) he
  rw [record_sum] at g
  exact g.symm

end
end FirstBatch.IV.Poisson.Cut
