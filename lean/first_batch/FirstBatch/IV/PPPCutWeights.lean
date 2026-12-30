import FirstBatch.IV.PPPCutIndep

/-! # Equation (3.11). Geometric decay from independent occupied tiles -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
noncomputable section

def q : ℝ := 1 - Real.exp (-(1/2))
def base (p : ℝ) := 1 - q + q * (2:ℝ)^(-p)
def decay (p : ℝ) := -Real.log (base p)
def factor (p : ℝ) (n : ℕ) := ((2:ℝ)^(-p))^n

lemma q_range : 0 < q ∧ q < 1 := by
  unfold q
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),sub_lt_self _ (Real.exp_pos _)⟩

lemma base_pos (p : ℝ) : 0 < base p :=
  add_pos (sub_pos.mpr q_range.2) (mul_pos q_range.1 (by positivity))

lemma base_lt {p : ℝ} (hp : 0 < p) : base p < 1 := by
  have e : (2:ℝ)^(-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold base
  linarith [mul_lt_mul_of_pos_left e q_range.1]

lemma decay_pos {p : ℝ} (hp : 0 < p) : 0 < decay p :=
  neg_pos.mpr (Real.log_neg (base_pos p) (base_lt hp))

lemma base_power (p : ℝ) (k : Index) :
    (base p)^(k.1 + k.2) = Real.exp (-decay p * ((k.1:ℝ)+k.2)) := by
  rw [decay,neg_neg,mul_comm,←Nat.cast_add,Real.exp_nat_mul,Real.exp_log (base_pos _)]

lemma discount_pow (p : ℝ) (n : ℕ) : discount n ^ p = factor p n := by
  rw [discount_rpow,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),factor,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

lemma discount_prod (p u : ℝ) (C : Cloud) (k : Index) :
    discount (Aij u C k.1 k.2) ^ p =
      ∏ i : Side k, factor p (active C (start u k i)) := by
  simp only [discount_pow,factor,←sum_active u C k,Finset.prod_pow_eq_pow_sum]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t p a : ℝ} {k : Index} {N : ℕ}

lemma factored {ι : Type*} (X : ι → Ω → ℝ) (h : iIndepFun X P)
    (m : ∀ i, Measurable (X i)) (S : Finset ι) :
    (∫ ω, ∏ i ∈ S, X i ω ∂P) = ∏ i ∈ S, ∫ ω, X i ω ∂P := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons j S hj ih =>
    have g := (h.indepFun_finset_prod_of_not_mem m hj).symm.integral_mul'
      (m j).aestronglyMeasurable (S.aemeasurable_prod' fun i _ => (m i).aemeasurable).aestronglyMeasurable
    simp only [prod_cons,←ih,←Finset.prod_apply]
    exact g

variable (h : Process P A ρ) (hr : Intensity ρ)
include h hr

lemma occupied_probability (ha : tile a ⊆ triangle N) :
    q ≤ P.real {ω | active (A N ω) a = 1} := by
  have e : {ω | active (A N ω) a = 1} = {ω | avoids (A N ω) (tile a)}ᶜ := by
    ext ω
    simp [avoids_count_zero,active,flag]
  have le := Real.exp_le_exp.mpr (neg_le_neg (tile_mean a hr))
  rw [e,measureReal_compl (h.measurable N _ (tile_measurable _) ha),
    show P.real Set.univ = 1 by simp,q,Measure.real,h.void N _ (tile_measurable _) ha,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact sub_le_sub_left le _

lemma tile_factor (ha : tile a ⊆ triangle N) (hp : 0 < p) :
    (∫ ω, factor p (active (A N ω) a) ∂P) ≤ base p := by
  let E := {ω | active (A N ω) a = 1}
  have m : Measurable (fun ω => active (A N ω) a) :=
    (measurable_of_countable flag).comp (h.count_measurable (tile_measurable a) ha)
  have he : MeasurableSet E := m (measurableSet_singleton _)
  have e : (fun ω => factor p (active (A N ω) a)) =
      fun ω => 1 - E.indicator (fun _ => 1 - (2:ℝ)^(-p)) ω := by
    funext ω
    by_cases hz : countIn (tile a) (A N ω) = 0 <;>
      simp [E,Set.indicator,active,flag,hz,factor]
  rw [e,integral_sub (integrable_const _) ((integrable_const _).indicator he),
    integral_indicator_const _ he,smul_eq_mul,show (∫ _ : Ω, (1:ℝ) ∂P) = 1 by simp,base]
  have z : 0 ≤ 1 - (2:ℝ)^(-p) := sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le
  have hh : q ≤ P.real E := occupied_probability h hr ha
  linarith [mul_le_mul_of_nonneg_right hh z]

variable (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N) (hk : k ∈ bins s u t)
include h₀ hs ht hn hk

theorem eq311 (hp : 0 < p) :
    (∫ ω, discount (Aij u (A N ω) k.1 k.2) ^ p ∂P) ≤ (base p)^(k.1+k.2) ∧
    (base p)^(k.1+k.2) ≤ Real.exp (-decay p * ((k.1:ℝ)+k.2)) := by
  let X := fun i : Side k => fun ω => factor p (active (A N ω) (start u k i))
  have m (i : Side k) : Measurable (X i) := (measurable_of_countable (factor p)).comp
    (record_measurable h h₀ hs ht hn hk (some i))
  have d : iIndepFun X P := (independent_tiles h h₀ hs ht hn hk hr).comp
    (fun _ => factor p) (fun _ => measurable_of_countable _)
  refine ⟨?_,(base_power p k).le⟩
  simp_rw [discount_prod p u _ k]
  rw [factored X d m]
  have e : (∏ _ : Side k, base p) = base p ^ (k.1+k.2) := by simp [Side]
  rw [←e]
  exact prod_le_prod (fun i _ => integral_nonneg (fun _ => by unfold X factor; positivity))
    (fun i _ => tile_factor h hr (region_subset h₀ hs ht hn hk (some i)) hp)

end
end FirstBatch.IV.Poisson.Cut
