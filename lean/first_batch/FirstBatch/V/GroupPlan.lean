import FirstBatch.V.Feasible
import FirstBatch.V.Grid
import FirstBatch.V.Confidence

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable {D : Cap} {m B δ : ℝ} {w v : Path} {g H : ℕ}

theorem median_congr (k : ℕ) (f g : ℕ → ℝ) (h : ∀ i < 2*k+1, f i = g i) :
    median k f = median k g := by
  unfold median
  apply Finset.inf'_congr _ rfl
  intro s hs
  unfold block
  split_ifs
  · exact Finset.sup'_congr _ rfl (fun i hi => h i (mem_range.mp ((mem_powerset.mp hs) hi)))
  · rfl

theorem combine_congr (k : ℕ) (f g : ℕ → Band) (h : ∀ i < 2*k+1, f i = g i) :
    combine k f = combine k g := by
  unfold combine
  rw [median_congr k _ (fun i => (g i).1) (fun i hi => congrArg Prod.fst (h i hi)),
    median_congr k _ (fun i => (g i).2) (fun i hi => congrArg Prod.snd (h i hi))]

def groupOffer (g H : ℕ) (m : ℝ) (w : Path) (i : ℕ) :=
  if (Nat.unpair i).1 < g then
    offerFor H m (grid w (Nat.unpair i).1) (Nat.unpair i).2 else 0

theorem groupOffer_pair {a : ℕ} (ha : a < g) (H : ℕ) (m : ℝ) (w : Path) (j : ℕ) :
    groupOffer g H m w (Nat.pair a j) = offerFor H m (grid w a) j := by
  simp [groupOffer,ha]

theorem groupOffer_finite (g : ℕ) (h : 0 < H) (m : ℝ) (w : Path) (i : ℕ)
    (hi : Nat.pair g (⌊m⌋₊+1) ≤ i) : groupOffer g H m w i = 0 := by
  unfold groupOffer
  split_ifs with hs
  · apply offer_finite h
    by_contra! no
    have q := (Nat.pair_lt_pair_left _ hs).trans (Nat.pair_lt_pair_right g no)
    rw [Nat.pair_unpair] at q
    omega
  · rfl

theorem group_budget (g H : ℕ) (hm : 0 ≤ m) (w : Path) (s : Finset ℕ) :
    (∑ i ∈ s, (billed (time w i) (groupOffer g H m w i):ℝ)) ≤ g*m := by
  let A := s.filter fun i => (Nat.unpair i).1 < g
  let V := s.image fun i => (Nat.unpair i).2
  let F (z : ℕ × ℕ) := paidFor H m (grid w z.1) z.2
  let G (i : ℕ) := (billed (time w i) (groupOffer g H m w i):ℝ)
  have e : ∑ i ∈ A, G i = ∑ i ∈ s, G i := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi g'
    have h : ¬(Nat.unpair i).1 < g := fun b => g' (mem_filter.mpr ⟨hi,b⟩)
    simp [G,groupOffer,h,billed_zero]
  have eq : (∑ i ∈ A, G i) = ∑ z ∈ A.image Nat.unpair, F z := by
    have inj : Function.Injective Nat.unpair := Nat.pairEquiv.symm.injective
    rw [sum_image inj.injOn]
    refine sum_congr rfl ?_
    intro i hi
    simp [G,F,groupOffer,(mem_filter.mp hi).2,paidFor,time,grid,Nat.pair_unpair]
  have sub : A.image Nat.unpair ⊆ range g ×ˢ V := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_range.mpr b,mem_image_of_mem _ a⟩
  change (∑ i ∈ s, G i) ≤ _
  rw [← e,eq]
  have p : (∑ z ∈ A.image Nat.unpair, F z) ≤ ∑ z ∈ range g ×ˢ V, F z :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
  apply p.trans
  rw [sum_product]
  exact (sum_le_sum (fun i _ => paid_total H hm (grid w i) V)).trans_eq
    (by simp)

theorem group_causal (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v) (i : ℕ)
    (q : ∀ j < i, matchAt w v j (groupOffer g H m w j)) :
    groupOffer g H m v i = groupOffer g H m w i := by
  unfold groupOffer
  split_ifs with a
  · apply offer_causal h hm (fun j => e _) _
    intro j hj
    have b := Nat.pair_lt_pair_right (Nat.unpair i).1 hj
    rw [Nat.pair_unpair] at b
    have z := q _ b
    rw [groupOffer_pair a] at z
    exact z
  · rfl

theorem group_readout (h : 0 < H) (hm : 0 ≤ m) (e : seeds w v)
    (q : ∀ i, matchAt w v i (groupOffer g H m w i)) (i : ℕ) (hi : i < g) :
    groupBand H m (grid v i) = groupBand H m (grid w i) := by
  apply band_known h hm (fun j => e _)
  intro j
  have r := q (Nat.pair i j)
  rw [groupOffer_pair hi] at r
  exact r

def hpEstimate (D : Cap) (B δ : ℝ) (w : Path) := point D B δ (grid w)

def reportedBand (D : Cap) (B δ : ℝ) (w : Path) := finalBand D B δ (grid w)

/-- Both endpoints are read from the same transcript as the midpoint. -/
def jointPlan (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    {p : Plan D B (hpEstimate D B δ) // ∀ w v, seeds w v →
      (∀ i, matchAt w v i (p.offer w i)) → reportedBand D B δ v = reportedBand D B δ w} := by
  by_cases s : B < 4 * groups δ ∨ D = some 0
  · have e : hpEstimate D B δ = fun _ => midpoint full := by
      funext w
      simp only [hpEstimate,point,finalBand,if_pos s]
    rw [e]
    exact ⟨Plan.constant _ hb.le _,fun _ _ _ _ => by simp [reportedBand,finalBand,s]⟩
  have neg := s
  push_neg at s
  let m := allowance B δ
  let H := horizon D m
  have a : 4 ≤ m := (group_large (log_min hd hs) s.1).1
  have h : 0 < H := horizon_pos s.2 a
  have hm : 0 ≤ m := by linarith
  refine ⟨{
    offer := groupOffer (groups δ) H m
    meas := ?_
    output := (point_meas D B hd hs).comp meas_grid
    finite := ⟨_,groupOffer_finite _ h m⟩
    cap := ?_
    budget := fun w t => (group_budget _ _ hm w t).trans (allowance_budget hb.le δ)
    causal := fun _ _ i e q => group_causal h hm e i q
    readout := ?_
  }, ?_⟩
  · intro i
    unfold groupOffer
    split_ifs
    · exact (meas_offerFor _ _ _).comp ((measurable_pi_apply _).comp meas_grid)
    · exact measurable_const
  · intro w i
    unfold groupOffer
    split_ifs
    · exact offer_cap _ _ _ _
    · exact zero_cap D
  · intro w v e q
    simp only [hpEstimate,point,finalBand,if_neg neg]
    exact congrArg midpoint (combine_congr _ _ _ (group_readout h hm e q))
  · intro w v e q
    simp only [reportedBand,finalBand,if_neg neg]
    exact combine_congr _ _ _ (group_readout h hm e q)

def hpPlan (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    Plan D B (hpEstimate D B δ) := (jointPlan D hb hd hs).1

#print axioms hpPlan

end
end FirstBatch.V
