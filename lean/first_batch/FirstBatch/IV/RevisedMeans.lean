import FirstBatch.IV.RevisedClock
import FirstBatch.IV.PPPWindow
import FirstBatch.IV.Sampling

namespace FirstBatch.IV.Revised
open Finset Filter Topology
open scoped Classical
noncomputable section


/-! The two means compared in §5.1. Row i of the pointer array has b
independent slots, indexed in Lean by (i-1,a). The Poisson box uses
left-closed, right-open cells as in (5.2). -/
open Real MeasureTheory Poisson
open scoped ENNReal

def landing {b : ℕ} (i j : ℕ) (ω : Sample b) : ℝ :=
  ∑ a : Fin b, if (ω (i-1,a)).val = j then (1:ℝ) else 0

theorem discrete_mean (b : ℕ) {i j : ℕ} (hji : j < i) :
    (∫ ω, landing i j ω ∂pointerLaw b) = (b:ℝ)/i := by
  have e : i-1+1 = i := by omega
  let k : Fin (i-1+1) := ⟨j,by omega⟩
  let E := fun a : Fin b => {ω : Sample b | ω (i-1,a) = k}
  have meas (a) : MeasurableSet (E a) :=
    (measurable_pi_apply _ ) (measurableSet_singleton _)
  have m (a) : (pointerLaw b).real (E a) = (i:ℝ)⁻¹ := by
    unfold Measure.real E
    rw [pointer_uniform]
    change (((↑(i-1:ℕ) : ℝ≥0∞)+1)⁻¹).toReal = _
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,e,ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have q : landing (b:=b) i j =
      fun ω => ∑ a, (E a).indicator (fun _ => (1:ℝ)) ω := by
    funext ω
    apply sum_congr rfl
    intro a _
    simp [E,k,Set.indicator,Fin.ext_iff]
  rw [q,integral_finset_sum]
  · have g (a) : (∫ ω, (E a).indicator (fun _ => (1:ℝ)) ω ∂pointerLaw b) = (i:ℝ)⁻¹ :=
      (integral_indicator_one (meas a)).trans (m a)
    simp only [g]
    simp [div_eq_mul_inv]
  · exact fun a _ => (integrable_const _).indicator (meas a)

def cell (c : ℝ) (i : ℕ) := Set.Ico (time c i) (time c (i+1))
def box (c : ℝ) (i j : ℕ) : Set Plane := cell c j ×ˢ cell c i
def stage (c : ℝ) (i : ℕ) := ⌈time c (i+1)⌉₊ + 1

lemma mono_time {c : ℝ} (hc : 0<c) : Monotone (time c) :=
  fun _ _ e => mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast e)) hc.le

lemma box_in {c : ℝ} (hc : 0<c) {i j : ℕ} (hji : j < i) : box c i j ⊆ triangle (stage c i) := by
  intro p hp
  have t : time c (i+1) < (stage c i:ℝ) := by
    rw [stage,Nat.cast_succ]
    linarith [Nat.le_ceil (time c (i+1))]
  exact ⟨le_trans (by unfold time; positivity) hp.1.1,
    hp.1.2.trans_le ((mono_time hc hji).trans hp.2.1),hp.2.2.trans t⟩

lemma box_volume {c : ℝ} (hc : 0<c) (i j) :
    volume.real (box c i j) = delta c j * delta c i := by
  rw [Measure.real,box,cell,cell,PPP.volume_rectangle,Real.volume_Ico,Real.volume_Ico,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr (mono_time hc (Nat.le_succ _))),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (mono_time hc (Nat.le_succ _)))]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud}

def mean (P : Measure Ω) (A : ℕ → Ω → Cloud) (c : ℝ) (i j : ℕ) :=
  ∫ ω, (countIn (box c i j) (A (stage c i) ω):ℝ) ∂P

theorem poisson_mean (h : Process P A volume) {c : ℝ} (hc : 0<c) {i j : ℕ} (hji : j < i) :
    mean P A c i j = delta c j * delta c i :=
  (h.count_mean intensity_volume (measurableSet_Ico.prod measurableSet_Ico)
    (box_in hc hji)).2.trans (box_volume hc i j)

/-- Matching the leading terms is equivalent to the specific clock
constant used in the coupling. This compares actual expectations. -/
theorem match_iff (h : Process P A volume) {c : ℝ} (hc : 0<c) {b : ℕ} (hb : 0<b)
    {i j : ℕ → ℕ} (hi : Tendsto i atTop atTop) (lt : ∀ᶠ k in atTop, j k < i k)
    (near : Tendsto (fun k => (j k:ℝ) / i k) atTop (𝓝 1)) :
    Tendsto (fun k => mean P A c (i k) (j k) /
      (∫ ω, landing (i k) (j k) ω ∂pointerLaw b)) atTop (𝓝 1) ↔
    c = speed b := by
  have e : (fun k => mean P A c (i k) (j k) /
      (∫ ω, landing (i k) (j k) ω ∂pointerLaw b)) =ᶠ[atTop]
      fun k => (i k:ℝ) * (delta c (j k) * delta c (i k)) / b := by
    filter_upwards [lt] with k hk
    rw [discrete_mean b hk,poisson_mean h hc hk,div_div_eq_mul_div,mul_comm]
  rw [tendsto_congr' e,← show 2*√(b:ℝ) = speed b from rfl,← clock_constant hc hi near]
  constructor
  · intro t
    simpa only [div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0),one_mul] using
      t.mul_const (b:ℝ)
  · intro t
    simpa only [div_self (by positivity : (b:ℝ) ≠ 0)] using t.div_const (b:ℝ)

#print axioms discrete_mean
#print axioms poisson_mean
#print axioms match_iff
end
end FirstBatch.IV.Revised
