import FirstBatch.VI.Connections
import FirstBatch.VI.ScaleLimits

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Filter Topology

/-! Definition 5.1 with real liminf and limsup. An eventual upper
bound is part of taking a *finite* real limsup in a conditionally
complete order. The lower bound zero holds for every ratio. -/
structure Admissible (h : ℕ → ℕ) (a b : ℝ) (K U : ℕ → ℕ) : Prop where
  grows : Tendsto h atTop atTop
  left : 0 ≤ a
  gap : a < b
  fst : LogMap K
  snd : LogMap U
  inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n
  bounded : IsBoundedUnder (· ≤ ·) atTop (ratio h K)
  lower : a/b < liminf (ratio h K) atTop
  upper : limsup (ratio h K) atTop < 1

variable {h K U : ℕ → ℕ} {a b : ℝ}

theorem Grows.tendsto (g : Grows h) : Tendsto h atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [g.tall m] with n hn
  exact (Nat.le_mul_of_pos_right _ (digit_pos _)).trans hn

lemma ratio_bound (h K : ℕ → ℕ) : IsBoundedUnder (· ≥ ·) atTop (ratio h K) :=
  ⟨0,eventually_map.mpr (Eventually.of_forall fun n => by
    change 0 ≤ ratio h K n
    unfold ratio
    positivity)⟩

namespace Admissible
variable (p : Admissible h a b K U)

include p

theorem toPair : Pair h a b K U :=
  Pair.of_liminf_limsup p.left p.gap p.fst p.snd p.inv p.bounded p.lower p.upper

theorem lower_pos : 0 < liminf (ratio h K) atTop :=
  (div_nonneg p.left (p.left.trans p.gap.le)).trans_lt p.lower

theorem bounds : liminf (ratio h K) atTop ≤ limsup (ratio h K) atTop :=
  liminf_le_limsup p.bounded (ratio_bound _ _)

theorem upper_pos : 0 < limsup (ratio h K) atTop := p.lower_pos.trans_le p.bounds

omit p in
theorem of_limit (g : Tendsto h atTop atTop) (ha : 0 ≤ a) (ab : a < b)
    (k : LogMap K) (u : LogMap U)
    (inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n)
    {r : ℝ} (lo : a/b < r) (hi : r < 1) (t : Tendsto (ratio h K) atTop (𝓝 r)) :
    Admissible h a b K U :=
  ⟨g,ha,ab,k,u,inv,⟨1,eventually_map.mpr (((tendsto_order.mp t).2 _ hi).mono
    fun _ l => l.le)⟩,t.liminf_eq.symm ▸ lo,t.limsup_eq.symm ▸ hi⟩

theorem U_top : Tendsto U atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [p.inv,eventually_ge_atTop m] with n hn hm
  exact hm.trans hn.2.1

theorem K_top : Tendsto K atTop atTop := by
  obtain ⟨v,hv,e⟩ := exists_between p.lower_pos
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp p.grows
  apply tendsto_atTop.2
  intro m
  let B := ∑ i ∈ Finset.range m, h i
  filter_upwards [eventually_lt_of_lt_liminf e (ratio_bound h K),
    p.grows.eventually (eventually_gt_atTop 0),t.eventually (eventually_gt_atTop ((B:ℝ)/v))]
    with n hn hp hg
  have pos : 0 < (h n:ℝ) := by exact_mod_cast hp
  have big : (B:ℝ) < (h (K n):ℝ) := by
    have w := (div_lt_iff₀ hv).mp (show (B:ℝ)/v < h n from hg)
    exact w.trans ((mul_comm _ _).trans_lt ((lt_div_iff₀ pos).mp hn))
  apply Nat.le_of_not_lt
  intro bad
  have low : h (K n) ≤ B :=
    Finset.single_le_sum (f:=h) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr bad)
  exact (not_le.mpr big) (by exact_mod_cast low)

theorem iter_top (j : ℕ) : Tendsto (K^[j]) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih => rw [Function.iterate_succ']; exact p.K_top.comp ih

theorem inverse_ratio :
    liminf (ratio h K) atTop ≤ liminf (fun n => (h n:ℝ) / h (U n)) atTop := by
  have b : IsBoundedUnder (· ≤ ·) atTop (fun n => (h n:ℝ) / h (U n)) := by
    refine ⟨1,eventually_map.mpr ?_⟩
    filter_upwards [p.inv,p.U_top.eventually (eventually_lt_of_limsup_lt p.upper p.bounded)]
      with n hn e
    have r : ratio h K (U n) < 1 := e
    rw [ratio,hn.2.2] at r
    exact r.le
  apply le_of_forall_lt_imp_le_of_dense
  intro v hv
  apply le_liminf_of_le b.isCoboundedUnder_ge
  filter_upwards [p.inv,p.U_top.eventually (eventually_lt_of_lt_liminf hv (ratio_bound _ _))]
    with n hn e
  have l : v < ratio h K (U n) := e
  rw [ratio,hn.2.2] at l
  exact l.le

#print axioms K_top
#print axioms inverse_ratio
end Admissible
end
end FirstBatch.VI
