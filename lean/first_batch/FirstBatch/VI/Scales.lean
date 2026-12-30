import FirstBatch.VI.ScaleLimits
import FirstBatch.VI.Roots

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Rates Filter Topology
noncomputable section

variable {p q : ℕ} {a b θ : ℝ}
theorem shrink_top (j : ℕ) : Tendsto (shrink j (j+1)) atTop atTop := by
  have a := nat_top.const_mul_atTop (frac_pos j)
  exact (tendsto_nat_floor_atTop.comp a).congr
    (fun n => (shrink_eq j n).symm)

theorem frac_power (ht : 0 < θ) (j : ℕ) :
    Tendsto (ratio (power θ) (shrink j (j+1))) atTop (𝓝 ((frac j)^θ)) := by
  have s := shrink_top j
  have r := (shrink_ratio j).rpow_const (p:=θ) (.inr ht.le)
  have h := (((power_ratio ht).comp s).mul r).div (power_ratio ht) one_ne_zero
  rw [one_mul,div_one] at h
  refine h.congr' ?_
  filter_upwards [s.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ),
    (power_top ht).eventually (eventually_gt_atTop 0)] with n hn hp hq
  simp only [Pi.div_apply,Function.comp_apply,ratio,id]
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp

theorem power_pair (ha : 0 ≤ a) (ab : a < b) (ht : 0 < θ) :
    ∃ K U, Pair (power θ) a b K U := by
  obtain ⟨j,lo,hi⟩ := choose_frac ha ab ht
  refine ⟨_,_,Pair.of_limit ha ab (term_length (shrink_ok j (j+1)))
    (term_length (top_ok j (j+1))) ?_ lo hi (frac_power ht j)⟩
  exact Eventually.of_forall (fun n => ⟨shrink_le (Nat.le_succ j) n,
    (inverse (Nat.le_succ j) n).2,(inverse (Nat.le_succ j) n).1⟩)

theorem roots_as_frac (j : ℕ) :
    LogMap (power (frac j)) ∧ LogMap (fun n : ℕ => ⌈(n:ℝ)^(frac j)⁻¹⌉₊) := by
  have rat : frac j = (↑(j+1):ℝ)/↑(j+2:ℕ) := by simp [frac]
  have inv : (frac j)⁻¹ = (↑(j+2):ℝ)/↑(j+1:ℕ) := by rw [rat,inv_div]
  rw [inv,rat]
  exact ⟨(lemmaC1 _ (by omega : 0<j+2)).1,(lemmaC1 _ (by omega : 0<j+1)).2⟩

theorem power_small (ht : 0 < θ) (hs : θ ≤ 1) (n : ℕ) : power θ n ≤ n := by
  by_cases hn : n=0
  · simp [hn,power,Real.zero_rpow ht.ne']
  · apply Nat.floor_le_of_le
    have p : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact (Real.rpow_le_rpow_of_exponent_le p hs).trans_eq (Real.rpow_one _)

theorem polylog_pair (ha : 0 ≤ a) (ab : a < b) (hp : 0 < p) :
    ∃ K U, Pair (polylog p) a b K U := by
  obtain ⟨j,lo,hi⟩ := choose_frac ha ab (by exact_mod_cast hp : (0:ℝ)<p)
  rw [Real.rpow_natCast] at lo hi
  obtain ⟨k,u⟩ := roots_as_frac j
  refine ⟨_,_,Pair.of_limit ha ab k u ?_ lo hi (polylog_ratio (frac_pos j) p)⟩
  apply Eventually.of_forall
  intro n
  have pos := frac_pos j
  have hs := (frac_lt j).le
  exact ⟨power_small pos hs n,inverse_roots pos hs n⟩

theorem polylog_log (p) : LogMap (polylog p) :=
  digit_log.post (F:=fun _ m => m^p) (fun _ y => y.pow p)

def outerRate (θ a : ℝ) (n : ℕ) := ⌊a * (n:ℝ)^θ⌋₊

theorem one_floor (ha : 0 ≤ a) (θ : ℝ) :
    Limited (outerRate θ a) = R (power θ) a := by
  funext f
  apply propext
  constructor
  · intro h
    rw [R,← add_constant _ ⌈a⌉₊]
    apply limited_mono _ _ _ f h
    intro n
    unfold outerRate rate power
    rw [← Nat.floor_add_natCast (by positivity)]
    apply Nat.floor_mono
    have x := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one ((n:ℝ)^θ)).le ha
    linarith only [x,Nat.le_ceil a]
  · apply limited_mono
    intro n
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ha)

theorem corollary67 (hp : 0 < p) (pq : p < q) (ha : 0 ≤ a) (ab : a < b) :
    let θ := (p:ℝ)/q
    Phase7B.Proper (Limited (outerRate θ a)) (Limited (outerRate θ b)) ∧
      ∃ f, L f ∧ AC f ∧ Limited (outerRate θ b) f ∧ ¬Limited (outerRate θ a) f := by
  intro θ
  have hq := hp.trans pq
  have ht : 0 < θ := by unfold θ; positivity
  have hs : θ < 1 := (div_lt_one (by positivity : 0<(q:ℝ))).mpr (by exact_mod_cast pq)
  obtain ⟨_,_,pair⟩ := power_pair ha ab ht
  rw [one_floor ha,one_floor (ha.trans ab.le)]
  exact theorem65 (lemmaC1 p hq).1 (power_grows ht hs) ha ab pair

theorem corollary68 (hp : 2 ≤ p) (ha : 0 ≤ a) (ab : a < b) :
    Strict (polylog p) a b := by
  obtain ⟨_,_,pair⟩ := polylog_pair ha ab (show 0 < p by omega)
  exact theorem65 (polylog_log p) (polylog_grows hp) ha ab pair

theorem explicit_zero {b : ℝ} {c : ℕ} (hc : 0 < c) (h : 1/(c:ℝ) ≤ b) :
    L (pad c) ∧ AC (pad c) ∧ R id b (pad c) ∧ ¬sublinearClass (pad c) := by
  have s := sublinear_gap hc
  have a := pad_upper c
  have t : LogMap (fun n => n/c) := term_length (len.div (Num.k _))
  refine ⟨a.1,ac_prefix t (fun n => Nat.div_le_self ..) (of_uniform I.hard_ac),
    rate_mono h _ ?_,s.2.2⟩
  rw [R,reciprocal]
  exact a.2

#print axioms corollary67
#print axioms corollary68
#print axioms explicit_zero
end
end FirstBatch.VI
