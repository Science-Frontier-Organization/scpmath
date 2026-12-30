import FirstBatch.IV.CLTPoissonSample
import FirstBatch.IV.CLTPoissonSpace

/-! # Finite control of the jumps of an arbitrary càdlàg path on the unit interval -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {ε : ℝ} {f : Trajectory}

lemma local_oscillation (hf : CadlagOnUnit f) (hε : 0 < ε) (x : ↥Grid.interval) :
    ∃ r > 0, ∀ s ∈ Grid.interval, ∀ t ∈ Grid.interval, dist s x.val < r →
      dist t x.val < r → (x.val ≤ s ↔ x.val ≤ t) → |f s - f t| < ε := by
  have hr : ∃ r > 0, ∀ s ∈ Grid.interval, x.val ≤ s → dist s x.val < r →
      dist (f s) (f x.val) < ε/2 := by
    rcases lt_or_eq_of_le x.property.2 with hx|hx
    · obtain ⟨r,hr,h⟩ := Metric.continuousWithinAt_iff.mp
        (hf.1 x.val ⟨x.property.1,hx⟩) _ (half_pos hε)
      exact ⟨r,hr,fun s _ hs hd => h hs hd⟩
    · refine ⟨1,one_pos,?_⟩
      intro s hs h _
      rw [le_antisymm (hs.2.trans_eq hx.symm) h,dist_self]
      exact half_pos hε
  have hl : ∃ l > 0, ∃ z : ℝ, ∀ s ∈ Grid.interval, s < x.val → dist s x.val < l →
      dist (f s) z < ε/2 := by
    rcases lt_or_eq_of_le x.property.1 with hx|hx
    · obtain ⟨z,hz⟩ := hf.2 x.val ⟨hx,x.property.2⟩
      obtain ⟨l,hl,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz _ (half_pos hε)
      exact ⟨l,hl,z,fun s _ hs hd => h hs hd⟩
    · exact ⟨1,one_pos,0,fun s hs h => (not_le_of_gt h (hx ▸ hs.1)).elim⟩
  obtain ⟨r,hr,h⟩ := hr
  obtain ⟨l,hl,z,k⟩ := hl
  refine ⟨min r l,lt_min hr hl,?_⟩
  intro s hs t ht h₁ h₂ he
  rw [← Real.dist_eq]
  by_cases u : x.val ≤ s
  · exact (dist_triangle_right _ _ (f x.val)).trans_lt
      ((add_lt_add (h s hs u (lt_min_iff.mp h₁).1)
        (h t ht (he.mp u) (lt_min_iff.mp h₂).1)).trans_eq (add_halves _))
  · exact (dist_triangle_right _ _ z).trans_lt
      ((add_lt_add (k s hs (lt_of_not_ge u) (lt_min_iff.mp h₁).2)
        (k t ht (lt_of_not_ge (mt he.mpr u)) (lt_min_iff.mp h₂).2)).trans_eq (add_halves _))

lemma finite_oscillation (hf : CadlagOnUnit f) (hε : 0 < ε) :
    ∃ S : Finset ℝ, (∀ x ∈ S, 0 ≤ x) ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∃ δ > 0, ∀ s ∈ Grid.interval, ∀ t ∈ Grid.interval, |s-t| < δ →
      (∀ x ∈ S, x ≤ s ↔ x ≤ t) → |f s - f t| < ε := by
  choose r hr ho using local_oscillation hf hε
  let U := fun x : ↥Grid.interval => Metric.ball x.val (r x/2)
  have hc : Grid.interval ⊆ ⋃ x, U x := fun t ht =>
    Set.mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact Grid.interval).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hc
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ D, δ < r x/2 := by
    rw [Filter.eventually_all_finset]
    exact fun x _ => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (hr x)))
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (hp.and hh).exists
  refine ⟨insert 0 (insert 1 (D.image Subtype.val)),?_,by simp,by simp,δ,hδ,?_⟩
  · intro x hx
    simp only [mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨p,_,rfl⟩
    · exact le_rfl
    · exact zero_le_one
    · exact p.property.1
  · intro s hs t ht hst he
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hD ht)
    obtain ⟨hx,hb⟩ := Set.mem_iUnion.mp hx
    have h₁ : dist t x.val < r x/2 := hb
    have h₂ : dist s x.val < r x := by
      apply (dist_triangle _ t _).trans_lt
      rw [Real.dist_eq s t]
      linarith [hd x hx]
    exact ho x s hs t ht h₂ (h₁.trans (half_lt_self (hr x))) (he _
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx))))

def sampleStep (n : ℕ) (z : Grid.Vector (n+1)) : Trajectory := fun t =>
  z ⟨min (meshTime n t) n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def samplePath (n : ℕ) (f : Trajectory) : Trajectory :=
  sampleStep n (fun i => f (knot n i.val))

theorem samplePath_near (hf : CadlagOnUnit f) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, J1Near (samplePath n f) f ε := by
  obtain ⟨S,hS,h₀,h₁,δ,hδ,h⟩ := finite_oscillation hf hε
  filter_upwards [eventually_gt_atTop 0,
    align_times S hS h₀ h₁ (lt_min (half_pos hδ) hε),
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually (gt_mem_nhds (half_pos hδ))]
      with n hn he hn'
  obtain ⟨e,he₀,he₁,hd,ha⟩ := he
  refine ⟨e,he₀,he₁,hd.mono (min_le_right _ _),?_⟩
  intro t ht
  have hu := iso_mem he₀ he₁ ht
  change |f (knot n (min (meshTime n (e t)) n)) - f t| < ε
  rw [min_eq_left (mesh_le n hu.2)]
  apply h _ ⟨by unfold knot; positivity, (locate hn hu).1.trans hu.2⟩ t ht
  · exact (abs_sub_le _ (e t) _).trans_lt ((add_lt_add
      ((knot_close hn hu).trans hn') (lt_min_iff.mp (hd t ht)).1).trans_eq (add_halves _))
  · intro x hx
    rw [rounded_iff hn hu.1,← ha x hx,e.le_iff_le]


end
end FirstBatch.IV.Poisson
