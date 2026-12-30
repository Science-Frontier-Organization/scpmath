import FirstBatch.V.Stopped
import Mathlib.Probability.IdentDistrib

/-! # V, §5.1 — stopped averages on the given probability space

We number rounds from zero, so Z 0 and Z 1 are the printed Z₁ and Z₂.
Both the largest affordable prefix and its reward average are computed
from the given sequences. The change of sample space in the proof keeps
each cost together with its reward. -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section

namespace Realized
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ} {M h : ℝ}

def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range n, X i ω

/-- The maximum in (5.1). It is attained almost surely, as proved below. -/
def N (X : ℕ → Ω → ℝ) (M : ℝ) (ω : Ω) := sSup {n | S X n ω ≤ M}

def W (X Z : ℕ → Ω → ℝ) (M : ℝ) (ω : Ω) :=
  (∑ i ∈ range (N X M ω), Z i ω) / N X M ω

lemma measurable_S (mx : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (S X n) :=
  Finset.measurable_sum _ fun i _ => mx i

lemma measurable_N (mx : ∀ i, Measurable (X i)) (hm : 0 ≤ M) :
    Measurable (N X M) := by
  let f (n : ℕ) (ω : Ω) := if S X n ω ≤ M then n else 0
  have eq (ω) : {n | S X n ω ≤ M} = Set.range (fun n => f n ω) := by
    ext n
    constructor
    · intro hn
      exact ⟨n,if_pos hn⟩
    · rintro ⟨k,rfl⟩
      change S X (f k ω) ω ≤ M
      unfold f
      split
      · assumption
      · simpa [S] using hm
  have mf (n) : Measurable (f n) :=
    Measurable.ite (measurableSet_le (measurable_S mx n) measurable_const)
      measurable_const measurable_const
  have hN : N X M = fun ω => ⨆ n, f n ω := funext fun ω => congrArg sSup (eq ω)
  rw [hN]
  exact Measurable.iSup mf

lemma measurable_W (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i)) (hm : 0 ≤ M) :
    Measurable (W X Z M) := by
  have g : Measurable (fun p : Ω × ℕ => S Z p.2 p.1 / p.2) :=
    measurable_from_prod_countable fun n => (measurable_S mz n).div_const (n : ℝ)
  exact g.comp (measurable_id.prodMk (measurable_N mx hm))

omit [IsProbabilityMeasure P] in
/-- Independence of whole observations and equality of their laws imply
the product law of the full sequence, on every probability space. -/
theorem path_law {U : ℕ → Ω → α} (mu : ∀ i, Measurable (U i))
    (hi : iIndepFun U P) {ν : Measure α} [IsProbabilityMeasure ν]
    (hd : ∀ i, P.map (U i) = ν) :
    MeasurePreserving (fun ω i => U i ω) P (iid ν) := by
  have m := measurable_pi_lambda (fun ω i => U i ω) mu
  refine ⟨m,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet ht)]
  have e : (fun ω i => U i ω) ⁻¹' Set.pi (↑s) t = ⋂ i ∈ s, U i ⁻¹' t i := by
    ext ω
    simp [Set.pi]
  rw [e,iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi s ht]
  refine prod_congr rfl fun i h => ?_
  rw [← Measure.map_apply (mu i) (ht i h), hd i]

omit [IsProbabilityMeasure P] in
/-- Identical laws for an observable pulled back along a measure-preserving map,
including modifications on a null set. -/
lemma pull {ν : Measure α} {u : Ω → α} (h : MeasurePreserving u P ν)
    {f : Ω → ℝ} {g : α → ℝ} (mg : Measurable g) (he : f =ᵐ[P] (g ∘ u)) :
    IdentDistrib f g P ν := by
  refine ⟨(mg.comp h.measurable).aemeasurable.congr he.symm,mg.aemeasurable,?_⟩
  rw [Measure.map_congr he,←Measure.map_map mg h.measurable,h.map_eq]

def clip (h : ℝ) (p : ℝ × ℝ) := min h (max 1 p.1)

lemma clip_cost (hh : 1 ≤ h) : Cost (clip h) h :=
  ⟨measurable_const.min (measurable_const.max measurable_fst),
    fun _ => le_min hh (le_max_left ..),fun _ => min_le_left ..⟩

lemma clip_eq {x z : ℝ} (hx : 1 ≤ x ∧ x ≤ h) : clip h (x,z) = x := by
  simp only [clip,max_eq_right hx.1,min_eq_right hx.2]

def pairs (X Z : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) := (X i ω, Z i ω)

omit [MeasurableSpace Ω] in
lemma count_eq (c : Cost (clip h) h) (hm : 0 ≤ M) {ω : Ω}
    (hw : ∀ i, 1 ≤ X i ω ∧ X i ω ≤ h) (Z : ℕ → Ω → ℝ) :
    N X M ω = done (clip h) M (pairs X Z ω) ∧
    IsGreatest {n | S X n ω ≤ M} (N X M ω) ∧
    ∀ n, N X M ω = n ↔ S X n ω ≤ M ∧ M < S X (n+1) ω := by
  have e (n) : spent (clip h) n (pairs X Z ω) = S X n ω :=
    sum_congr rfl fun i _ => clip_eq (hw i)
  have g : IsGreatest {n | S X n ω ≤ M} (done (clip h) M (pairs X Z ω)) := by
    constructor
    · change S X _ _ ≤ _
      rw [← e]
      exact Cost.fits _ hm
    · intro n hn
      rw [c.done_ge _ hm n,e]
      exact hn
  have hN : N X M ω = done (clip h) M (pairs X Z ω) := g.csSup_eq
  refine ⟨hN,hN.symm ▸ g,fun n => ?_⟩
  rw [hN,c.done_eq _ hm n,e,e]

end Realized

open Realized
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → ℝ} {M h : ℝ}

/-- Lemma 5.1, equations (5.1)–(5.5), for i.i.d. pairs on an arbitrary
probability space. It suffices to check the cost bound and second moment on the
first pair. Independence within a pair is not required. The variance is
Mathlib's variance under P. -/
theorem lemma51_realized
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun i ω => (X i ω,Z i ω)) P)
    (hd : ∀ i, IdentDistrib (fun ω => (X i ω,Z i ω)) (fun ω => (X 0 ω,Z 0 ω)) P P)
    (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ h)
    (hz : MemLp (Z 0) 2 P) (hh : 3*h < M) :
    Measurable (N X M) ∧ Measurable (W X Z M) ∧
    (∀ᵐ ω ∂P, IsGreatest {n | S X n ω ≤ M} (N X M ω) ∧
      3 ≤ N X M ω ∧ N X M ω ≤ ⌊M⌋₊ ∧
      ∀ n, N X M ω = n ↔ S X n ω ≤ M ∧ M < S X (n+1) ω) ∧
    (∀ i, MemLp (X i) 2 P ∧ MemLp (Z i) 2 P) ∧
    MemLp (fun ω => (N X M ω : ℝ)) 2 P ∧ MemLp (W X Z M) 2 P ∧
    Integrable (fun ω => (Z 0 ω - Z 1 ω)^2 / (2*N X M ω)) P ∧
    (∫ ω, W X Z M ω ∂P) = (∫ ω, Z 0 ω ∂P) ∧
    ProbabilityTheory.variance (W X Z M) P =
      (∫ ω, (Z 0 ω - Z 1 ω)^2 / (2*N X M ω) ∂P) ∧
    ProbabilityTheory.variance (Z 0) P * (∫ ω, X 0 ω ∂P) / (M+2*h) ≤
      ProbabilityTheory.variance (W X Z M) P ∧
    ProbabilityTheory.variance (W X Z M) P ≤
      ProbabilityTheory.variance (Z 0) P * (∫ ω, X 0 ω ∂P) / (M-3*h) := by
  obtain ⟨ω₀,h₀⟩ := hx.exists
  have h1 := h₀.1.trans h₀.2
  have hm : 0 ≤ M := by linarith
  have c := clip_cost h1
  have ha : ∀ᵐ ω ∂P, ∀ i, 1 ≤ X i ω ∧ X i ω ≤ h :=
    ae_all_iff.mpr fun i =>
      ((hd i).symm.comp measurable_fst).ae_mem_snd (t := Set.Icc 1 h) measurableSet_Icc hx
  let U (i : ℕ) (ω : Ω) := (X i ω,Z i ω)
  have mu (i : ℕ) : Measurable (U i) := (mx i).prodMk (mz i)
  let ν := P.map (U 0)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map (mu 0).aemeasurable
  have first : MeasurePreserving (U 0) P ν := ⟨mu 0,rfl⟩
  have path : MeasurePreserving (pairs X Z) P (iid ν) :=
    path_law mu hi (fun i => (hd i).map_eq)
  let z : ℝ × ℝ → ℝ := Prod.snd
  have mz' : Measurable z := measurable_snd
  have zlaw : IdentDistrib (Z 0) z P ν := pull first mz' (EventuallyEq.rfl)
  have xlaw : IdentDistrib (X 0) (clip h) P ν := by
    apply pull first c.meas
    filter_upwards [hx] with ω hω
    exact (clip_eq hω).symm
  have hz' := zlaw.memLp_snd hz
  have nlaw : ∀ᵐ ω ∂P, N X M ω = done (clip h) M (pairs X Z ω) :=
    ha.mono fun _ hw => (count_eq c hm hw Z).1
  have wlaw : IdentDistrib (W X Z M) (stopped (clip h) z M) P (iid ν) := by
    apply pull path (c.meas_stopped hm mz')
    filter_upwards [nlaw] with ω hω
    rw [W,hω]
    rfl
  let d (w : ℕ → ℝ × ℝ) := (z (w 0) - z (w 1))^2 / (2*done (clip h) M w)
  have md : Measurable d := by
    have mn := c.meas_done hm
    unfold d
    fun_prop
  have dlaw : IdentDistrib (fun ω => (Z 0 ω - Z 1 ω)^2 / (2*N X M ω)) d P (iid ν) := by
    apply pull path md
    filter_upwards [nlaw] with ω hω
    rw [hω]
    rfl
  refine ⟨measurable_N mx hm,measurable_W mx mz hm,?_,?_,?_,
    wlaw.memLp_iff.mpr (stopped_lp ν c hm hz'),dlaw.integrable_iff.mpr ?_,?_⟩
  · filter_upwards [ha] with ω hw
    obtain ⟨he,hg,hf⟩ := count_eq c hm hw Z
    refine ⟨hg,?_,?_,hf⟩
    · rw [he]
      exact c.done_three _ hm hh.le
    · rw [he]
      exact c.done_le _ hm
  · intro i
    refine ⟨MemLp.of_bound (mx i).aestronglyMeasurable h ?_,
      ((hd i).comp measurable_snd).memLp_iff.mpr hz⟩
    filter_upwards [ha] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hw i).1)]
    exact (hw i).2
  · have mn : Measurable (fun ω => (N X M ω : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_N mx hm)
    refine MemLp.of_bound mn.aestronglyMeasurable (⌊M⌋₊ : ℝ) ?_
    filter_upwards [nlaw] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),hω]
    exact Nat.cast_le.mpr (c.done_le _ hm)
  · have t := partition ν c hm (fun w => c.done_three w hm hh.le)
      (fun n w => diff z w / n) (fun n => (diff_int ν hz').div_const n)
    simpa only [d,diff,div_mul_eq_div_div] using t.1
  · rw [wlaw.integral_eq,zlaw.integral_eq,wlaw.variance_eq,zlaw.variance_eq,
      xlaw.integral_eq,dlaw.integral_eq,
      ProbabilityTheory.variance_eq_integral wlaw.aemeasurable_snd,
      ProbabilityTheory.variance_eq_integral zlaw.aemeasurable_snd]
    exact lemma51 ν c hh mz' hz'

#print axioms lemma51_realized

end
end FirstBatch.V
