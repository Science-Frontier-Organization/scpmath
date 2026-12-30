import FirstBatch.V.RetryModel

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

variable (κ : Kernel I ℕ) [IsMarkovKernel κ]

def expectOn (g : UnitDraw → ℝ) (z : Latent × I) :=
  ∫ n, g ((z.1,n),z.2) ∂κ z.1.1

theorem testOn {g : UnitDraw → ℝ} (t : Test g) : Test (expectOn κ g) := by
  let k : Kernel (Latent × I) ℕ := (waitKernel κ).comap Prod.fst measurable_fst
  have a : Test (fun x : (Latent × I) × ℕ => g ((x.1.1,x.2),x.1.2)) :=
    t.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact a.inner (κ:=k)

theorem testParam {g : UnitDraw → ℝ} (t : Test g) :
    Test (fun x => ∫ u : I, expectOn κ g (x,u)) :=
  (testOn κ t).inner (κ:=Kernel.const Latent volume)

theorem sample_le (ν : Measure I) [IsProbabilityMeasure ν] (p : Profile I)
    {g h : UnitDraw → ℝ} (t : Test g) (s : Test h)
    (e : ∀ x u, expectOn κ g (x,u) ≤ expectOn κ h (x,u)) :
    ∫ x, g x ∂sample κ (p.law ν) ≤ ∫ x, h x ∂sample κ (p.law ν) := by
  rw [bern_cond κ ν p g t,bern_cond κ ν p h s]
  refine integral_mono ((testParam κ t).int _) ((testParam κ s).int _) ?_
  intro x
  have m : Measurable (fun u : I => (x,u)) := measurable_const.prodMk measurable_id
  exact integral_mono (((testOn κ t).comp m).int _) (((testOn κ s).comp m).int _) (e x)

theorem one_le (ν : Measure I) [IsProbabilityMeasure ν] (p : Profile I) (i : ℕ)
    {g h : History → ℝ} (t : Test g) (s : Test h)
    (e : ∀ w x u, expectOn κ (fun z => g (Function.update w i z)) (x,u) ≤
      expectOn κ (fun z => h (Function.update w i z)) (x,u)) :
    ∫ w, g w ∂experiment κ (p.law ν) ≤ ∫ w, h w ∂experiment κ (p.law ν) := by
  let μ := sample κ (p.law ν)
  rw [resample μ i t.meas (t.int _),resample μ i s.meas (s.int _)]
  refine integral_mono (((t.comp (refresh_meas i)).int ((iid μ).prod μ)).integral_prod_left)
    (((s.comp (refresh_meas i)).int ((iid μ).prod μ)).integral_prod_left) ?_
  intro w
  have m : Measurable (fun z : UnitDraw => Function.update w i z) :=
    (refresh_meas i).comp (measurable_const.prodMk measurable_id)
  exact sample_le κ ν p (t.comp m) (s.comp m) (e w)

/-- The one-step geometric hazard, even when the unit is chosen after
previous failures. A can depend on the waiting time away from the tail. -/
theorem hazard (g : Geometric κ) (q : I) {j : ℕ} (hj : 0 < j)
    {K c : ℝ} (hc : 0 ≤ c) (hk : (q:ℝ) * K ≤ c)
    (A : Set ℕ) (ha : j ∈ A → ∀ n, j ≤ n ∨ n = 0 → n ∈ A) :
    (∫ n, ({j} ∩ A : Set ℕ).indicator (fun _ => K) n ∂κ q) ≤
    ∫ n, A.indicator (fun _ => c) n ∂κ q := by
  rw [integral_indicator_const _ (Set.to_countable _).measurableSet,
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,smul_eq_mul]
  by_cases h : j ∈ A
  · rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h),g q j hj]
    calc
      _ = (κ q).real {n | j ≤ n ∨ n = 0} * ((q:ℝ)*K) := by ring
      _ ≤ (κ q).real A * c :=
        (mul_le_mul_of_nonneg_left hk measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_right (measureReal_mono (fun n hn => ha h n hn)) hc)
  · have e : ({j} : Set ℕ) ∩ A = ∅ := by
      ext n
      constructor
      · rintro ⟨e,hn⟩
        rw [Set.mem_singleton_iff.mp e] at hn
        exact (h hn).elim
      · simp
    rw [e,measureReal_empty,zero_mul]
    exact mul_nonneg measureReal_nonneg hc

end Retry

end
end FirstBatch.V
