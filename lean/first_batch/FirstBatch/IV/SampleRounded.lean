import FirstBatch.IV.SampleData

namespace FirstBatch.IV.Checks.Sample
open Real
noncomputable section

/-! Appendix B.1, the two printed pairs of descriptive statistics.
The six-place enclosures are strict, so no tie-breaking convention is needed.
No estimate about the population is inferred from these records. -/

def normalizer (b : ℕ) : ℝ := 2 * √((b:ℝ)*16384)

def reported (l : List Row) (b : ℕ) (m v : ℝ) : Prop :=
  |mean l / normalizer b - m| < 1/2000000 ∧
  |sampleVariance l / normalizer b - v| < 1/2000000

lemma one_scale : normalizer 1 = 256 := by
  have h : √(16384:ℝ) = 128 := by rw [sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [normalizer,h]

lemma two_scale : 362.03867196 < normalizer 2 ∧ normalizer 2 < 362.03867198 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 32768)
  have a := sqrt_nonneg (32768:ℝ)
  norm_num [normalizer]
  constructor <;> nlinarith

theorem printed1 : reported sample1 1 0.933614 0.092217 := by
  obtain ⟨a,b,c,d⟩ := stats record1
  unfold reported
  rw [one_scale,abs_lt,abs_lt]
  norm_num at a b c d ⊢
  exact ⟨by constructor <;> linarith only [a,b],by constructor <;> linarith only [c,d]⟩

theorem printed2 : reported sample2 2 0.932846 0.091525 := by
  have l := two_scale
  have p : 0 < normalizer 2 := by linarith only [l]
  obtain ⟨a,b,c,d⟩ := stats record2
  unfold reported
  rw [abs_lt,abs_lt]
  simp only [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ p,div_lt_iff₀ p]
  norm_num at a b c d ⊢
  exact ⟨by constructor <;> linarith only [a,b,l],by constructor <;> linarith only [c,d,l]⟩

#print axioms printed1
#print axioms printed2

end
end FirstBatch.IV.Checks.Sample
