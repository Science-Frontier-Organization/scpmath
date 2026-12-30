import FirstBatch.VI.Admissible

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Filter Topology

namespace Admissible
variable {h K U : ℕ → ℕ} {a b : ℝ} (p : Admissible h a b K U)
include p

/-- The actual telescoping identity on the eventual positive tail. -/
theorem telescope (j : ℕ) :
    ∀ᶠ n in atTop, ratio h (K^[j]) n =
      ∏ i ∈ Finset.range j, ratio h K (K^[i] n) := by
  induction j with
  | zero =>
    filter_upwards [p.grows.eventually (eventually_gt_atTop 0)] with n hn
    simp [ratio,hn.ne']
  | succ j ih =>
    filter_upwards [ih,(p.grows.comp (p.iter_top j)).eventually (eventually_gt_atTop 0)]
      with n hn hg
    rw [Finset.prod_range_succ,←hn,Function.iterate_succ']
    have pos : (h (K^[j] n):ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < h (K^[j] n) from hg).ne'
    simp only [ratio,Function.comp_apply]
    rw [mul_comm,div_mul_div_cancel₀ pos]

theorem product_bound {s : ℝ} (hs : limsup (ratio h K) atTop < s) (j : ℕ) :
    ∀ᶠ n in atTop, ratio h (K^[j]) n ≤ s^j := by
  have t := eventually_lt_of_limsup_lt hs p.bounded
  have e : ∀ᶠ n in atTop, ∀ i ∈ Finset.range j, ratio h K (K^[i] n) < s :=
    (Finset.eventually_all _).mpr fun i _ => (p.iter_top i).eventually t
  filter_upwards [p.telescope j,e] with n hn he
  rw [hn]
  simpa only [Finset.prod_const,Finset.card_range] using
    (Finset.prod_le_prod (s:=Finset.range j)
      (f:=fun i => ratio h K (K^[i] n)) (g:=fun _ => s)
      (by intros; unfold ratio; positivity) (fun i hi => (he i hi).le))

/-- Display (3), including j = 0. -/
theorem eq3 (j : ℕ) :
    limsup (ratio h (K^[j])) atTop ≤ (limsup (ratio h K) atTop)^j := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have u : Tendsto (fun y : ℝ => y^j) (𝓝[>] (limsup (ratio h K) atTop))
      (𝓝 ((limsup (ratio h K) atTop)^j)) :=
    (continuousAt_id.pow j).continuousWithinAt
  obtain ⟨s,e,v⟩ := ((eventually_mem_nhdsWithin).and ((tendsto_order.mp u).2 _ ht)).exists
  exact (limsup_le_of_le (ratio_bound h (K^[j])).isCoboundedUnder_le
    (p.product_bound e j)).trans v.le

/-- The strict estimate for every larger real coefficient. -/
theorem inverse_bound {s : ℝ} (hs : a / liminf (ratio h K) atTop < s) :
    ∀ᶠ n in atTop, a * h (U n) / h n < s := by
  have pos := (div_nonneg p.left p.lower_pos.le).trans_lt hs
  have low : a/s < liminf (ratio h K) atTop :=
    (div_lt_iff₀ pos).mpr ((div_lt_iff₀ p.lower_pos).mp hs |>.trans_eq (mul_comm _ _))
  filter_upwards [p.inv,p.U_top.eventually (eventually_lt_of_lt_liminf low (ratio_bound _ _)),
    p.grows.eventually (eventually_gt_atTop 0),
    (p.grows.comp p.U_top).eventually (eventually_gt_atTop 0)] with n hn he hp hq
  have r : a/s < ratio h K (U n) := he
  have z : (0:ℝ) < h (U n) := by exact_mod_cast (show 0 < h (U n) from hq)
  rw [ratio,hn.2.2,div_lt_div_iff₀ pos z] at r
  rw [div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ) < h n),mul_comm s]
  exact r

/-- Display (4) also allows the endpoint a = 0. -/
theorem eq4 :
    limsup (fun n => a * h (U n) / h n) atTop ≤ a / liminf (ratio h K) atTop ∧
    a / liminf (ratio h K) atTop < b := by
  have hb := p.left.trans_lt p.gap
  have e := (div_lt_iff₀ hb).mp p.lower
  refine ⟨?_,(div_lt_iff₀ p.lower_pos).mpr (e.trans_eq (mul_comm _ _))⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have bound : IsBoundedUnder (· ≥ ·) atTop (fun n => a * h (U n) / h n) := by
    have := p.left
    exact ⟨0,eventually_map.mpr (Eventually.of_forall fun n => by
      change 0 ≤ a * (h (U n):ℝ) / h n
      positivity)⟩
  exact limsup_le_of_le bound.isCoboundedUnder_le ((p.inverse_bound ht).mono fun _ h => h.le)

#print axioms eq3
#print axioms eq4
end Admissible
end
end FirstBatch.VI
