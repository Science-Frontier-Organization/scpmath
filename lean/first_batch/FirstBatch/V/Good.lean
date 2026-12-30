import FirstBatch.V.RMS
import FirstBatch.V.Counts

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real

theorem deviation (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {m a : ℝ}
    (hf : MemLp f 2 μ) (hp : 0 < a) (hm : 0 < m) (h : variance f μ ≤ 8*a^2/m) :
    μ.real {x | 16*a/√m < |f x - ∫ y, f y ∂μ|} ≤ 1/32 := by
  let A := {x | 16*a/√m < |f x - ∫ y, f y ∂μ|}
  let t := 16*a/√m
  have ht : 0 < t := by unfold t; positivity
  have e (x) (hx : x ∈ A) : t^2 ≤ (f x - ∫ y, f y ∂μ)^2 := by
    rw [←sq_abs (f x - _)]
    exact pow_le_pow_left₀ ht.le (le_of_lt hx) _
  have i := (hf.sub (memLp_const (∫ y, f y ∂μ))).integrable_sq
  have b := markov_on μ (A:=A) (sq_nonneg t) (fun x => sq_nonneg (f x - ∫ y, f y ∂μ)) i e
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  refine (b.trans h).trans_eq ?_
  unfold t
  rw [div_pow,Real.sq_sqrt hm.le]
  ring

def good (H : ℕ) (m a l u : ℝ) (w : Path) : Prop :=
  m/(64*a) ≤ (done (cost H) m w:ℝ)+1 ∧ (done (cost H) m w:ℝ)+1 ≤ 65*m/a ∧
  |raw H m w-l| ≤ 16*a/√m ∧ |rawJ H m w-u| ≤ 16*a/√m

variable {H : ℕ} {m : ℝ}

theorem meas_good (h : 0 < H) (hm : 0 < m) (a l u : ℝ) :
    MeasurableSet {w | good H m a l u w} := by
  have c := cost_bounds h
  have n := (measurable_of_countable (fun n : ℕ => (n:ℝ)+1)).comp (c.meas_done hm.le)
  have z := (continuous_abs.measurable.comp ((c.meas_stopped hm.le (meas_obs H)).sub_const l))
  have j := (continuous_abs.measurable.comp ((c.meas_stopped hm.le (meas_proxy H)).sub_const u))
  exact (measurableSet_le measurable_const n).inter ((measurableSet_le n measurable_const).inter
    ((measurableSet_le z measurable_const).inter (measurableSet_le j measurable_const)))

theorem union_four (μ : Measure α) [IsProbabilityMeasure μ] (A B C D : Set α) :
    μ.real (A ∪ B ∪ C ∪ D) ≤ μ.real A + μ.real B + μ.real C + μ.real D :=
  (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)

/-- Lemma 6.2. The bounds on counts and both raw averages are simultaneous. -/
theorem lemma62 (P : Measure Case) [IsProbabilityMeasure P] (h : 0 < H)
    (hm : 4*(H:ℝ) ≤ m) :
    let a := half H (marginal P)
    let l := lowerMean (some H) P
    let u := mass (some H) (marginal P)
    (iid (experiment P)).real {w | good H m a l u w}ᶜ ≤ 1/10 := by
  intro a l u
  let R := experiment P
  let ν := iid R
  have c := cost_bounds h
  have ph : 0 < (H:ℝ) := by positivity
  have pm : 0 < m := by linarith
  have pa : 0 < a := zero_lt_one.trans_le (half_min _ h)
  have c' : Cost (cost H) m := ⟨c.meas,c.lo,fun x => (c.hi x).trans (by linarith)⟩
  have j := mean_cost P h
  have am : a ≤ m := j.1.trans (by
    simpa using integral_mono (cost_int P h) (integrable_const m) c'.hi)
  have k := lemma61 R c' pm pa j.1 j.2 (show (0:ℝ)<64 by norm_num)
  have s := raw_stats P h hm
  have z := deviation ν (stopped_lp R c pm.le (obs_lp P H)) pa pm s.2.1
  have b := deviation ν (stopped_lp R c pm.le (proxy_lp P H)) pa pm s.2.2.2
  unfold raw rawJ at s
  rw [s.1] at z
  rw [s.2.2.1] at b
  let A := {w | done (cost H) m w < ⌊m/(64*a)⌋₊}
  let B := {w | ⌈64*m/a⌉₊ ≤ done (cost H) m w}
  let C := {w | 16*a/√m < |raw H m w-l|}
  let D := {w | 16*a/√m < |rawJ H m w-u|}
  have q : {w | good H m a l u w}ᶜ ⊆ A ∪ B ∪ C ∪ D := by
    intro w hw
    by_contra g
    simp only [A,B,C,D,Set.mem_union,Set.mem_setOf_eq,not_or,not_lt,not_le] at g
    apply hw
    refine ⟨?_,?_,g.1.2,g.2⟩
    · linarith [Nat.lt_floor_add_one (m/(64*a)),(Nat.cast_le (α:=ℝ)).mpr g.1.1.1]
    · have e : (done (cost H) m w:ℝ) < 64*m/a :=
        lt_of_not_ge (fun t => (not_le.mpr g.1.1.2) (Nat.ceil_le.mpr t))
      apply (le_div_iff₀ pa).mpr
      linarith [(lt_div_iff₀ pa).mp e]
  refine (measureReal_mono (μ:=ν) q).trans ((union_four ν A B C D).trans ?_)
  have k1 : ν.real A ≤ 2/64 := k.1
  have k2 : ν.real B ≤ 1/160 := k.2.trans tiny_tail.le
  change ν.real C ≤ 1/32 at z
  change ν.real D ≤ 1/32 at b
  linarith only [k1,k2,z,b]

#print axioms lemma62

end
end FirstBatch.V
