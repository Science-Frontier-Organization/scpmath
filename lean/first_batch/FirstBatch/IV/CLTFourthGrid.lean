import FirstBatch.IV.CLTFourth

/-! # IV (4.18)–(4.23). Real starting times and normalized grid increments -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v C s t T : ℝ} {i j : ℕ}

/-- The estimate holds also for noninteger h = t-s, provided h ≥ 1. -/
theorem Process.increment_fourth (p : Process P A volume) (g : Absolute μ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → 1 ≤ t-s →
      Fourth P (fun ω => F A ω t - F A ω s - μ*(t-s)) (C*(t-s)^2) := by
  obtain ⟨C,hC,h⟩ := p.integer_fourth g
  refine ⟨16*(9*C+|2*μ|^4),by positivity,?_⟩
  intro s t hs hd
  let a := ⌊s⌋₊
  let b := ⌊t⌋₊
  have ha : (a:ℝ) ≤ s := Nat.floor_le hs
  have hb : (b:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hs' : s < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : t < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hab : a+1 ≤ b :=
    (Nat.le_floor_iff (by linarith : 0 ≤ t)).mpr (by rw [Nat.cast_succ]; linarith)
  have h₁ := (h (a+1) b hab).add (Fourth.const (- (2*μ)))
  have h₂ := (h a (b+1) (by omega)).add (Fourth.const (2*μ))
  refine (h₁.between h₂ (((p.F_coord t).sub (p.F_coord s)).sub_const _) ?_).of_le ?_
  · filter_upwards [p.consistent] with ω hω
    have hm : Monotone (F A ω) := F_mono hω
    simp only [centeredAt,Nat.cast_succ]
    constructor
    · nlinarith [hm hb,hm hs'.le,mul_nonneg g.strict.1.le
        (show 0 ≤ 2 - (t-s-((b:ℝ)-((a:ℝ)+1))) by linarith)]
    · nlinarith [hm ht'.le,hm ha,mul_nonneg g.strict.1.le
        (show 0 ≤ 2 - (((b:ℝ)+1-a)-(t-s)) by linarith)]
  · rw [abs_neg,Nat.cast_succ,Nat.cast_succ]
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ (b:ℝ)-(a+1))
        (show (b:ℝ)-(a+1) ≤ 3*(t-s) by linarith) 2) hC
    have h₄ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ (b:ℝ)+1-a)
        (show (b:ℝ)+1-a ≤ 3*(t-s) by linarith) 2) hC
    have h₅ := le_mul_of_one_le_right (show 0 ≤ |2*μ|^4 by positivity) (one_le_pow₀ hd (n := 2))
    linarith

omit [IsProbabilityMeasure P] in
/-- Fourth moments of centered observations at any two integer knots. -/
lemma OnIntegers.normalized (h : OnIntegers P A μ C) (hv : 0 < v) (hT : 0 < T)
    (hij : i ≤ j) :
    Fourth P (fun ω => Y A μ v T ω ((j:ℝ)/T) - Y A μ v T ω ((i:ℝ)/T))
      (C/v^2 * ((j:ℝ)/T - i/T)^2) := by
  refine ((h i j hij).scale (Real.sqrt (v*T))⁻¹).congr
    (Y := fun ω => Y A μ v T ω ((j:ℝ)/T) - Y A μ v T ω ((i:ℝ)/T)) ?_ |>.of_le ?_
  · intro ω
    simp only [Y,mul_div_cancel₀ _ hT.ne',centeredAt]
    ring
  · rw [abs_of_pos (by positivity : 0 < (Real.sqrt (v*T))⁻¹),inv_pow,
      show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity),mul_pow,← sub_div,div_pow]
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure P] in
lemma OnIntegers.unit (h : OnIntegers P A μ C) (hv : 0 < v) (hT : 0 < T) (i : ℕ) :
    Fourth P (fun ω => Y A μ v T ω (↑(i+1:ℕ)/T) - Y A μ v T ω ((i:ℝ)/T))
      (C/v^2 / T^2) := by
  have hh := h.normalized hv hT (Nat.le_succ i)
  rw [Nat.cast_succ]
  rwa [← sub_div,Nat.cast_succ,add_sub_cancel_left,div_pow,one_pow,mul_one_div] at hh


end
end FirstBatch.IV.Poisson
