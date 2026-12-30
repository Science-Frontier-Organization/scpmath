import FirstBatch.V.Criterion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Asymptotics
variable (F : Measure ℕ) [IsProbabilityMeasure F]
def tail (g : ℕ → ℝ) (n : ℕ) := F.real {t | (n:ℝ) < g t}

def layers (g : ℕ → ℝ) (N t : ℕ) := ∑ n ∈ range N, if (n:ℝ) < g t then (1:ℝ) else 0

theorem layers_eq (g : ℕ → ℝ) (N t : ℕ) :
    layers g N t = (↑(min N ⌈g t⌉₊) : ℝ) := by
  unfold layers
  rw [sum_boole]
  have e : (range N).filter (fun n : ℕ => (n:ℝ) < g t) = range (min N ⌈g t⌉₊) := by
    ext n
    simp [lt_min_iff,Nat.lt_ceil]
  rw [e,card_range]

theorem layers_int (g : ℕ → ℝ) (N : ℕ) : Integrable (layers g N) F :=
  bounded_int (C:=N) (measurable_of_countable _) (fun t => by
    rw [layers_eq]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_left _ _)⟩)

theorem layer_mean (g : ℕ → ℝ) (N : ℕ) :
    ∫ t, layers g N t ∂F = ∑ n ∈ range N, tail F g n := by
  have i (n : ℕ) : Integrable (fun t => if (n:ℝ) < g t then (1:ℝ) else 0) F := by
    refine bounded_int (C:=1) (measurable_of_countable _) (fun t => ?_)
    split_ifs <;> norm_num
  unfold layers
  rw [integral_finset_sum _ (fun n _ => i n)]
  refine sum_congr rfl fun n _ => ?_
  have ms : MeasurableSet {t | (n:ℝ) < g t} := (Set.to_countable _).measurableSet
  simpa [Set.indicator,tail] using integral_indicator_const (μ:=F) (1:ℝ) ms

theorem tail_criterion (g : ℕ → ℝ) (h : ∀ t, 0 ≤ g t) :
    Integrable g F ↔ Summable (tail F g) := by
  have nn (n : ℕ) : 0 ≤ tail F g n := measureReal_nonneg
  constructor
  · intro i
    apply summable_of_sum_le nn (c:=∫ t, g t+1 ∂F)
    intro s
    obtain ⟨N,hN⟩ := exists_nat_subset_range s
    refine (sum_le_sum_of_subset_of_nonneg hN (fun j _ _ => nn j)).trans ?_
    rw [← layer_mean]
    apply integral_mono (layers_int F g N) (i.add (integrable_const _))
    intro t
    rw [layers_eq]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (h t)).le
  · intro q
    refine bounded_mct F (f:=layers g) (C:=∑' n, tail F g n) (measurable_of_countable _)
      h (fun _ => measurable_of_countable _) (fun n t => by rw [layers_eq]; positivity)
      (layers_int F g) ?_ ?_ ?_
    · intro j k hj t
      rw [layers_eq,layers_eq]
      exact Nat.cast_le.mpr (min_le_min hj le_rfl)
    · intro t
      refine ⟨⌈g t⌉₊,?_⟩
      rw [layers_eq,min_self]
      exact Nat.le_ceil _
    · intro n
      rw [layer_mean]
      exact q.sum_le_tsum _ (fun i _ => nn _)

def ReciprocalTail (F : Measure ℕ) := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
  ∀ᶠ n : ℕ in atTop, a / n ≤ F.real {t | n < t} ∧ F.real {t | n < t} ≤ b / n

theorem heavy_example (asym : ReciprocalTail F) :
    ¬Integrable (fun t : ℕ => (t:ℝ)) F ∧ Integrable rootTime F := by
  obtain ⟨a,b,ha,_,h⟩ := asym
  constructor
  · intro hi
    have s := (tail_criterion F (fun t => (t:ℝ)) (fun _ => Nat.cast_nonneg _)).mp hi
    apply Real.not_summable_one_div_natCast
    apply (summable_mul_left_iff ha.ne').mp
    apply Summable.of_norm_bounded_eventually_nat _ s
    filter_upwards [h] with n hn
    simpa [tail,Real.norm_eq_abs,abs_of_nonneg ha.le,mul_one_div] using hn.1
  · apply (tail_criterion F _ (fun _ => sqrt_nonneg _)).mpr
    have s := (Real.summable_one_div_nat_pow.mpr (by decide : (1:ℕ) < 2)).mul_left b
    apply Summable.of_norm_bounded_eventually_nat _ s
    obtain ⟨n0,g⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop n0] with n hn
    have e : {t : ℕ | (n:ℝ) < rootTime t} = {t : ℕ | n^2 < t} := by
      ext t
      simp only [Set.mem_setOf_eq,rootTime,Real.lt_sqrt (Nat.cast_nonneg n)]
      exact_mod_cast Iff.rfl
    erw [tail,e,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,mul_one_div]
    have v := (g (n^2) (hn.trans (Nat.le_self_pow (by decide) _))).2
    simpa using v

theorem eq28 (asym : ReciprocalTail F) :
    ¬Integrable (fun t : ℕ => (t:ℝ)) F ∧ Integrable rootTime F ∧
    (∫ t, rootTime t ∂F) = (∫ s in Set.Ioi 0, F.real {t | s < rootTime t}) ∧
    (∫ t, rootTime t ∂F) = (∫ s : ℝ in Set.Ioi 0, F.real {t | s^2 < (t:ℝ)}) := by
  have p := heavy_example F asym
  have i := p.2.integral_eq_integral_meas_lt (Eventually.of_forall fun t => sqrt_nonneg _)
  refine ⟨p.1,p.2,i,i.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have e : {t : ℕ | s < rootTime t} = {t : ℕ | s^2 < (t:ℝ)} := by
    ext t
    exact Real.lt_sqrt (le_of_lt hs)
  exact congrArg F.real e

#print axioms eq28

end
end FirstBatch.V
