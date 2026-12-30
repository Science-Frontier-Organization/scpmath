import FirstBatch.IV.CLTFDD

/-! # IV §4.3. From disjoint increments to a path on a coarse partition -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d k n : ℕ} {s t δ : ℝ}

def knot (d k : ℕ) := (k:ℝ) / d
def leftTime (d : ℕ) : Vector d := fun i => knot d i.val
def rightTime (d : ℕ) : Vector d := fun i => knot d (i.val+1)

lemma uniform_inside (d : ℕ) : Inside (leftTime d) (rightTime d) := by
  intro i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  unfold leftTime rightTime knot
  refine ⟨by positivity,?_,?_⟩
  · gcongr
    omega
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt)

lemma uniform_separated (d : ℕ) : Separated (leftTime d) (rightTime d) := by
  intro i j ne
  unfold leftTime rightTime knot
  rcases lt_or_gt_of_ne ne with h|h
  · left
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from h))
      (Nat.cast_nonneg _)
  · right
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show j.val+1 ≤ i.val from h))
      (Nat.cast_nonneg _)

lemma knot_gap (i : Fin d) :
    rightTime d i - leftTime d i = 1/(d:ℝ) := by
  unfold rightTime leftTime knot
  push_cast
  ring

lemma locate (hd : 0 < d) (ht : t ∈ Set.Icc 0 1) :
    knot d (meshTime d t) ≤ t ∧ t < knot d (meshTime d t+1) := by
  unfold knot meshTime
  have hp : (0:ℝ) < d := by positivity
  rw [div_le_iff₀ hp,lt_div_iff₀ hp,Nat.cast_add,Nat.cast_one,mul_comm t]
  exact ⟨Nat.floor_le (mul_nonneg hp.le ht.1),Nat.lt_floor_add_one _⟩

lemma knot_end (hd : 0 < d) : knot d d = 1 := div_self (by positivity)

lemma knot_close (hd : 0 < d) (ht : t ∈ Set.Icc 0 1) :
    |knot d (meshTime d t) - t| < 1/(d:ℝ) := by
  obtain ⟨l,r⟩ := locate hd ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
  unfold knot at *
  rw [Nat.cast_add,Nat.cast_one,add_div] at r
  linarith

lemma mesh_width (hd : 0 < d) (hn : d ≤ n) (i : Fin d) :
    (↑(meshTime n (rightTime d i) - meshTime n (leftTime d i) : ℕ) : ℝ) ≤
      2*(n:ℝ)/d := by
  obtain ⟨a,b,_⟩ := uniform_inside d i
  refine (mesh_gap a b.le).le.trans ?_
  rw [knot_gap,mul_one_div,mul_div_assoc]
  have hl : (1:ℝ) ≤ (n:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  linarith

def partialSum (k : ℕ) (z : Vector d) :=
  ∑ i : Fin d, if i.val < k then z i else 0

def steps (z : Vector d) : Trajectory := fun t => partialSum (meshTime d t) z

def sampled (d : ℕ) (f : Trajectory) := steps (diffVec (leftTime d) (rightTime d) f)

lemma partialSum_succ (hk : k < d) (z : Vector d) :
    partialSum (k+1) z = partialSum k z + z ⟨k,hk⟩ := by
  unfold partialSum
  calc
    _ = ∑ i : Fin d, ((if i.val < k then z i else 0) +
        if i = ⟨k,hk⟩ then z i else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy i.val k with h|h|h
      · simp [h,show i.val < k+1 by omega,show i ≠ ⟨k,hk⟩ from fun e => by subst i; simp at h]
      · simp [show i = ⟨k,hk⟩ from Fin.ext h]
      · simp [show ¬ i.val < k+1 by omega,show ¬ i.val < k by omega,
          show i ≠ ⟨k,hk⟩ from fun e => by subst i; simp at h]
    _ = _ := by rw [sum_add_distrib]; simp

lemma prefix_sum (r : ℕ → ℝ) (hk : k ≤ d) :
    partialSum k (fun i : Fin d => r (i.val+1) - r i.val) = r k - r 0 := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partialSum_succ hk,ih (by omega)]
    dsimp only
    ring

lemma sampled_eq (ht : t ∈ Set.Icc 0 1) (d : ℕ) (f : Trajectory) (h : f 0 = 0) :
    sampled d f t = f (knot d (meshTime d t)) := by
  have e := prefix_sum (fun i => f (knot d i)) (mesh_le d ht.2)
  dsimp only at e
  rw [show knot d 0 = 0 by simp [knot],h,sub_zero] at e
  exact e

lemma steps_bound (x y : Vector d) (t : ℝ) :
    |steps x t - steps y t| ≤ ∑ i, |x i - y i| := by
  unfold steps partialSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  split <;> simp

lemma steps_close (hd : 0 < d) (hδ : 0 < δ) {x y : Vector d}
    (he : dist x y < δ / d) : NearOn (Set.Icc 0 1) (steps x) (steps y) δ := by
  intro t _
  refine (steps_bound x y t).trans_lt ?_
  have h := (dist_pi_lt_iff (by positivity : 0 < δ/(d:ℝ))).mp he
  calc
    _ < ∑ _i : Fin d, δ/(d:ℝ) := by
      have hi : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,mem_univ _⟩
      exact sum_lt_sum_of_nonempty hi (fun i _ => by simpa [Real.dist_eq] using h i)
    _ = δ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

lemma sampled_tends {f : Trajectory} (h : f 0 = 0) (hc : ContinuousOn f (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in atTop, NearOn (Set.Icc 0 1) (sampled d f) f δ := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨ε,hε,hq⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with d hd he
  intro t ht
  rw [sampled_eq ht d f h,← Real.dist_eq]
  have H : knot d (meshTime d t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold knot; positivity, (locate hd ht).1.trans ht.2⟩
  apply hq _ H _ ht
  rw [Real.dist_eq]
  exact (knot_close hd ht).trans he


end
end FirstBatch.IV.Grid
