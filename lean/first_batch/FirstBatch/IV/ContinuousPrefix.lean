import FirstBatch.IV.Mismatch
import FirstBatch.IV.Stripe

/-! # Lifting the simultaneous rounded-grid estimate to a genuine Poisson process -/

open MeasureTheory Filter Topology Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

def prefixMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => max (prefixMax f n) (f (n+1))

lemma prefixMax_le {f : ℕ → ℝ} {x : ℝ} {n : ℕ} (h : ∀ m ≤ n, f m ≤ x) :
    prefixMax f n ≤ x := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact max_le (ih fun m hm => h m (hm.trans (Nat.le_succ n))) (h _ le_rfl)

lemma le_prefixMax (f : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n) : f m ≤ prefixMax f n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he|hl
    · subst m
      exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ hl)).trans (le_max_left _ _)

lemma prefixMax_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ → ℝ} (h : ∀ n, AEMeasurable (fun ω => X ω n) P) (n : ℕ) :
    AEMeasurable (fun ω => prefixMax (X ω) n) P := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.sup (h (n+1))

namespace Poisson
open ClockGrid Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {b n q m : ℕ}

def meshCloud (b n : ℕ) (A : ℕ → Ω → Cloud) (ω : Ω) :=
  raster (mesh b n) (horizon b n) (A (horizon b n) ω)

def prefixGap (b n : ℕ) (A : ℕ → Ω → Cloud) (ω : Ω) :=
  prefixMax (fun m => |observed b n (meshCloud b n A ω) m - F A ω (clock b (m+1))|) n

omit [MeasurableSpace Ω] in
lemma prefixGap_nonneg (b n : ℕ) (A : ℕ → Ω → Cloud) (ω : Ω) : 0 ≤ prefixGap b n A ω :=
  (abs_nonneg _).trans (le_prefixMax (fun m =>
    |observed b n (meshCloud b n A ω) m - F A ω (clock b (m+1))|) (Nat.zero_le n))

omit [IsProbabilityMeasure P] in
lemma Process.prefixGap_ae (h : Process P A volume) (b n : ℕ) :
    AEMeasurable (prefixGap b n A) P := by
  apply prefixMax_ae
  intro m
  have hm : Measurable (fun S => observed b n S m) := fun _ _ => MeasurableSpace.measurableSet_top
  exact (((hm.comp (h.raster_measurable (mesh_pos b n) (horizon b n))).aemeasurable).sub
    (h.F_coord _)).abs

def gapControl (b n q : ℕ) (S : Grid.Config) := Grid.mismatch q S + stripeCost b n q S

lemma gapControl_nonneg (b n q : ℕ) (S : Grid.Config) : 0 ≤ gapControl b n q S :=
  add_nonneg (mismatch_nonneg _ _) (stripeCost_nonneg _ _ _ _)

def gapConstant (k : ℕ) : ℝ := combine k (mismatchBound k) ((1+(k:ℝ))^k)

lemma gapConstant_nonneg (k : ℕ) : 0 ≤ gapConstant k := by
  have := mismatchBound_nonneg k
  unfold gapConstant combine
  positivity

lemma gap_moment (b n : ℕ) (hq : 0 < q) (k : ℕ) :
    (Grid.law (mesh b n*q) (horizon b n)).avg (fun S => gapControl b n q S ^ k) ≤
      gapConstant k :=
  moment_add (mismatch_nonneg q) (stripeCost_nonneg b n q)
    (mismatch_moment hq (mesh_pos b n) (mesh_cube b n) k) (stripe_moment b n hq k)

lemma gap_single (hq : 0 < q) (hm : m ≤ n) (b : ℕ) (S : Cloud) :
    let R := raster (mesh b n*q) (horizon b n) S
    |observed b n (raster (mesh b n) (horizon b n) S) m -
      part (mesh b n*q) (clock b (m+1)) R| ≤ gapControl b n q R := by
  intro R
  have hh := project_prefix hq (mark_bound b (mesh_length b n) (Nat.succ_le_succ hm)) R
  rw [show project (group q) (horizon b n*mesh b n) R =
    raster (mesh b n) (horizon b n) S from raster_refines hq _ _ _,abs_sub_comm] at hh
  have he := stripe_delete b n q R hm
  refine (abs_sub_le _ _ _).trans (add_le_add hh ?_)
  rw [abs_of_nonneg he.1]
  exact he.2

omit [IsProbabilityMeasure P] in
theorem Process.gap_eventual (h : Process P A volume) (b n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ q : ℕ in atTop,
      prefixGap b n A ω ≤ gapControl b n (q+1)
        (raster (mesh b n*(q+1)) (horizon b n) (A (horizon b n) ω)) := by
  let M := fun q : ℕ => mesh b n*(q+1)
  have ht : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun q => (Nat.le_succ q).trans
       (Nat.le_mul_of_pos_left _ (mesh_pos b n))) tendsto_id
  have H : ∀ᵐ ω ∂P, ∀ m ≤ n, ∀ᶠ q : ℕ in atTop,
      part (M q) (clock b (m+1)) (raster (M q) (horizon b n) (A (horizon b n) ω)) =
        F A ω (clock b (m+1)) := by
    refine ae_all_iff.mpr fun m => ?_
    by_cases hm : m ≤ n
    · have hh : clock b (m+1) ≤ horizon b n :=
        (clock_mono _ (Nat.succ_le_succ hm)).trans (by linarith [horizon_ge b n])
      filter_upwards [h.raster_window hh 0] with ω he _
      filter_upwards [ht.eventually he] with q hq
      rw [show atCell (M q) 0 = 0 by simp [atCell]] at hq
      exact hq
    · simp [hm]
  filter_upwards [H] with ω he
  have hu : ∀ᶠ q : ℕ in atTop, ∀ m ∈ range (n+1),
      part (M q) (clock b (m+1)) (raster (M q) (horizon b n) (A (horizon b n) ω)) =
        F A ω (clock b (m+1)) :=
    (eventually_all_finset _).mpr fun m hm => he m (Nat.le_of_lt_succ (mem_range.mp hm))
  filter_upwards [hu] with q hq
  apply prefixMax_le
  intro m hm
  rw [← hq m (mem_range.mpr (Nat.lt_succ_of_le hm))]
  exact gap_single (Nat.succ_pos q) hm b _

theorem Process.prefixGap_moment (h : Process P A volume) (b n k : ℕ) :
    Integrable (fun ω => prefixGap b n A ω ^ k) P ∧
      (∫ ω, prefixGap b n A ω ^ k ∂P) ≤ gapConstant k := by
  refine h.raster_bound (N := horizon b n) ((h.prefixGap_ae b n).pow_const k)
    (ae_of_all _ fun _ => pow_nonneg (prefixGap_nonneg _ _ _ _) _)
    (fun q => mesh b n * (q+1)) (fun q => Nat.mul_pos (mesh_pos b n) (Nat.succ_pos q))
    (fun q S => gapControl b n (q+1) S ^ k) ?_
    (fun _ _ _ => pow_nonneg (gapControl_nonneg _ _ _ _) _) (fun _ => gap_moment _ _ (Nat.succ_pos _) _)
  filter_upwards [h.gap_eventual b n] with ω he
  exact he.mono fun _ hu => pow_le_pow_left₀ (prefixGap_nonneg _ _ _ _) hu _

end Poisson
end
end FirstBatch.IV
