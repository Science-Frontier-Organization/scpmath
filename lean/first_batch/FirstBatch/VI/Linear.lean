import FirstBatch.VI.Saturation
import FirstBatch.VI.Wider
import Plateau
import ExplicitPad
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Rates Phase6B.Boolean
open Filter Topology
noncomputable section

def frac (j : ℕ) : ℝ := ((j:ℝ)+1) / ((j:ℝ)+2)
theorem frac_pos (j) : 0 < frac j := by unfold frac; positivity
theorem frac_lt (j) : frac j < 1 := by
  unfold frac
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem frac_tendsto : Tendsto frac atTop (𝓝 1) := by
  have a := (tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  apply a.congr'
  filter_upwards with n
  norm_num [Function.comp,frac,add_assoc]

theorem choose_frac {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : 0 < t) :
    ∃ j, a/b < (frac j)^t ∧ (frac j)^t < 1 := by
  have lim : Tendsto (fun j => (frac j)^t) atTop (𝓝 1) := by
    simpa using frac_tendsto.rpow_const (p:=t) (.inr ht.le)
  obtain ⟨j,hj⟩ := ((tendsto_order.mp lim).1 _ ((div_lt_one (ha.trans_lt hab)).mpr hab)).exists
  exact ⟨j,hj,Real.rpow_lt_one (frac_pos j).le (frac_lt j) ht⟩

theorem shrink_le {a h : ℕ} (lt : a ≤ h) (n) : shrink a h n ≤ n := by
  apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.succ_le_succ lt)))
  exact le_of_eq (Nat.mul_div_cancel n (Nat.succ_pos h))

theorem shrink_eq (j n : ℕ) : shrink j (j+1) n = ⌊frac j * n⌋₊ := by
  have e : frac j * n = (↑(n*(j+1)) : ℝ) / ↑(j+1+1 : ℕ) := by
    unfold frac
    push_cast
    rw [div_mul_eq_mul_div,mul_comm]
    ring_nf
  rw [e,Nat.floor_div_natCast,Nat.floor_natCast]
  rfl

theorem shrink_ratio (j) :
    Tendsto (ratio id (shrink j (j+1))) atTop (𝓝 (frac j)) := by
  have h := frac_pos j
  have co : Tendsto (fun n : ℕ => frac j * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  have a := (tendsto_nat_floor_div_atTop.comp co).mul_const (frac j)
  rw [one_mul] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,ratio,id,shrink_eq]
  field_simp
  ring

theorem linear_pair {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ K U, Pair id a b K U ∧ (∀ n, K n ≤ n) := by
  obtain ⟨j,lo,hi⟩ := choose_frac ha hab (show (0:ℝ)<1 by norm_num)
  rw [Real.rpow_one] at lo hi
  have le := shrink_le (Nat.le_succ j)
  refine ⟨_,_,Pair.of_limit ha hab (term_length (shrink_ok j (j+1)))
    (term_length (top_ok j (j+1))) ?_ lo hi (shrink_ratio j),le⟩
  exact Eventually.of_forall (fun n => ⟨le n,(inverse (Nat.le_succ j) n).2,
    (inverse (Nat.le_succ j) n).1⟩)

theorem star_linear : Star id = NL := by
  funext f
  apply propext
  constructor
  · rintro ⟨c,_,hc⟩
    exact subset_NL _ hc
  · intro hf
    refine ⟨1,zero_lt_one,?_⟩
    have e : rate id 1 = id := by funext n; simp [rate]
    rw [R,e]
    exact full f hf

theorem corollary53 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (R id a = R id b ↔ R id a = NL) ∧
    (Meet L (R id a) = Meet L (R id b) ↔ Phase7B.Sub L (R id a)) := by
  obtain ⟨_,_,p,_⟩ := linear_pair ha hab
  have h := theorem52 p ha hab
  have e : Meet L NL = L := funext fun _ => propext ⟨And.left,fun l => ⟨l,subset_L l⟩⟩
  rwa [star_linear,e] at h

theorem proposition54 {a b d : ℕ} (ab : a < b) (bd : b ≤ d) {f}
    (hi : NL f) (lo : ¬At a d f) :
    ∃ h, a ≤ h ∧ h < d ∧ At b d (changed (shrink a h) f) ∧
      ¬ At a d (changed (shrink a h) f) ∧
      (L f → L (changed (shrink a h) f)) ∧ (AC f → AC (changed (shrink a h) f)) := by
  obtain ⟨h,ah,hd,u,v⟩ := list_witness ab bd hi lo
  exact ⟨h,ah,hd,u,v,scale_L (shrink_ok a h),
    ac_prefix (term_length (shrink_ok a h)) (shrink_le ah)⟩

theorem reciprocal (d : ℕ) : rate id (1/(d:ℝ)) = fun n => n / d := by
  funext n
  unfold rate
  simp only [id,one_div,inv_mul_eq_div,Nat.floor_div_natCast,Nat.floor_natCast]

def Strict (h : ℕ → ℕ) (a b : ℝ) :=
  Phase7B.Proper (R h a) (R h b) ∧
  ∃ f, L f ∧ AC f ∧ R h b f ∧ ¬R h a f

theorem from_hardness {a b : ℝ} {h K U} (ha : 0 ≤ a) (ab : a < b)
    (p : Pair h a b K U) {f} (l : L f) (ac : AC f) (upper : Star h f)
    (lower : ¬R h a f) : Strict h a b := by
  obtain ⟨j,hj,x,y,z⟩ := saturation_witness p.clip (ha.trans_lt ab) upper lower
  exact ⟨⟨rate_mono ab.le,_,hj,x⟩,_,y l,z (fun n => min_le_right ..) ac,hj,x⟩

/-- Includes the larger range of Remark 6.4. -/
theorem theorem62_wide {a b : ℝ} (ha : 0 ≤ a) (ab : a < b)
    (bound : a ≤ 1/((7*step : ℕ):ℝ)) : Strict id a b := by
  obtain ⟨K,U,p,_⟩ := linear_pair ha ab
  refine from_hardness ha ab p Verifier.in_L (of_uniform I.hard_ac)
    (by rw [star_linear]; exact subset_L Verifier.in_L) ?_
  intro h
  have v := rate_mono bound _ h
  rw [R,reciprocal] at v
  exact appendixB v

theorem theorem62 {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (bound : a ≤ 1/(den:ℝ)) :
    Strict id a b := by
  apply theorem62_wide ha ab
  refine bound.trans (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast Nat.mul_pos (by decide : 0<7) Phase6B.Ports.step_pos
  · exact_mod_cast (show 7*step ≤ den by unfold den; omega)

#print axioms corollary53
#print axioms proposition54
#print axioms theorem62_wide
#print axioms theorem62
end
end FirstBatch.VI
