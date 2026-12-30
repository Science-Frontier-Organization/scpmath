import FirstBatch.IV.CLTPoissonClock
import FirstBatch.IV.J1Transfer

/-! # Aligning finitely many jumps with a fine time grid -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


lemma knot_separation (S : Finset ℝ) :
    ∃ r > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y| := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y| := by
    rw [Filter.eventually_all_finset]
    intro x _
    rw [Filter.eventually_all_finset]
    intro y _
    by_cases he : x = y
    · simp [he]
    · have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), r < |x-y| :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr he)))
      exact hv.mono fun _ hr _ => hr.le
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp.and h).exists

def tent (r x z : ℝ) := max 0 (1 - |z-x|/r)

lemma tent_bounds {r : ℝ} (hr : 0 < r) (x z : ℝ) :
    0 ≤ tent r x z ∧ tent r x z ≤ 1 := by
  have h : 0 ≤ |z-x|/r := by positivity
  exact ⟨le_max_left ..,max_le (by norm_num) (by linarith)⟩

lemma tent_delta {r : ℝ} (hr : 0 < r) (x a b : ℝ) :
    |tent r x a - tent r x b| ≤ |a-b|/r := by
  have h (u w : ℝ) : tent r x u ≤ tent r x w + |u-w|/r := by
    unfold tent
    refine max_le (add_nonneg (le_max_left ..) (by positivity)) ?_
    have h₁ := abs_sub_abs_le_abs_sub (w-x) (u-x)
    rw [sub_sub_sub_cancel_right,abs_sub_comm w u] at h₁
    have h₂ := div_le_div_of_nonneg_right h₁ hr.le
    rw [sub_div] at h₂
    linarith [le_max_right (0:ℝ) (1-|w-x|/r)]
  have h' := h b a
  rw [abs_sub_comm b a] at h'
  exact abs_le.mpr ⟨by linarith, by linarith [h a b]⟩

/-- Independent, small displacements of finitely many real points extend
to an order isomorphism close to the identity. -/
theorem extend_displacements (S : Finset ℝ) {r δ : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|)
    (hδ : 0 ≤ δ) (hs : (S.card:ℝ)*δ < r)
    (w : ℝ → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ δ) :
    ∃ e : ℝ ≃o ℝ, (∀ x ∈ S, e x = x+w x) ∧
      ∀ z, z ≤ e z ∧ e z ≤ z + S.card*δ := by
  let D (z : ℝ) := ∑ x ∈ S, w x * tent r x z
  let f (z : ℝ) := z + D z
  have hD (z : ℝ) : 0 ≤ D z ∧ D z ≤ S.card*δ := by
    constructor
    · exact sum_nonneg fun x hx => mul_nonneg (hw x hx).1 (tent_bounds hr x z).1
    · refine (sum_le_sum fun x hx =>
        (mul_le_of_le_one_right (hw x hx).1 (tent_bounds hr x z).2).trans (hw x hx).2).trans_eq ?_
      rw [sum_const,nsmul_eq_mul]
  have hmono : StrictMono f := by
    intro a b hab
    have h₁ : |D a - D b| ≤ S.card*δ*(|a-b|/r) := by
      unfold D
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _x ∈ S, δ*(|a-b|/r) := by
          refine sum_le_sum fun x hx => ?_
          rw [← mul_sub,abs_mul,abs_of_nonneg (hw x hx).1]
          exact mul_le_mul (hw x hx).2 (tent_delta hr x a b) (abs_nonneg _) hδ
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    have h₂ : S.card*δ*(|a-b|/r) < b-a := by
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hab),← mul_div_assoc,div_lt_iff₀ hr]
      exact (mul_lt_mul_of_pos_right hs (sub_pos.mpr hab)).trans_eq (mul_comm _ _)
    unfold f
    linarith [le_abs_self (D a-D b)]
  have hsurj : Function.Surjective f := by
    have hc : Continuous f := by unfold f D tent; fun_prop
    intro y
    let z := y - S.card*δ
    have hzy : z ≤ y := sub_le_self _ (by positivity)
    have hz : f z ≤ y := by unfold f; linarith [(hD z).2,show z=y-S.card*δ from rfl]
    have hy : y ≤ f y := le_add_of_nonneg_right (hD y).1
    obtain ⟨u,_,e⟩ := intermediate_value_Icc hzy hc.continuousOn (show y ∈ Set.Icc (f z) (f y)
      from ⟨hz,hy⟩)
    exact ⟨u,e⟩
  refine ⟨hmono.orderIsoOfSurjective f hsurj,?_,fun z =>
    ⟨le_add_of_nonneg_right (hD z).1,add_le_add le_rfl (hD z).2⟩⟩
  intro x hx
  change x + D x = x + w x
  unfold D
  rw [sum_eq_single_of_mem x hx]
  · simp [tent]
  · intro y hy hne
    have u := (one_le_div hr).mpr (hsep x hx y hy hne.symm)
    simp [tent,max_eq_left (by linarith : 1-|x-y|/r ≤ 0)]

def upward (n : ℕ) (x : ℝ) := (⌈(n:ℝ)*x⌉₊:ℝ) / n

theorem align_times (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧
      NearOn Grid.interval e id δ ∧ ∀ x ∈ S, e x = upward n x := by
  obtain ⟨r,hr,sep⟩ := knot_separation S
  have h := tendsto_const_div_atTop_nhds_zero_nat (S.card:ℝ)
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (lt_min hr hδ))] with n hn hh
  rw [← mul_one_div] at hh
  obtain ⟨e,he,hb⟩ := extend_displacements S hr sep (by positivity)
    (lt_min_iff.mp hh).1 (fun x => upward n x - x) (by
      intro x hx
      have h₁ := Nat.le_ceil ((n:ℝ)*x)
      have h₂ := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (hS x hx))
      unfold upward
      rw [sub_nonneg,le_div_iff₀ (by positivity),sub_le_iff_le_add,
        div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
      constructor <;> linarith)
  have ht (x : ℝ) (hx : x ∈ S) : e x = upward n x := by
    rw [he x hx]
    ring
  refine ⟨e,?_,?_,?_,ht⟩
  · simp [ht 0 h₀,upward]
  · simp [ht 1 h₁,upward,(show (n:ℝ) ≠ 0 by positivity)]
  · intro t _
    rw [id_eq,abs_of_nonneg (sub_nonneg.mpr (hb t).1)]
    linarith [(hb t).2,(lt_min_iff.mp hh).2]


end
end FirstBatch.IV.Poisson
