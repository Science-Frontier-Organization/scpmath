import FirstBatch.III.Finite
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Order.Compact

/-! # Finite optimal transport

The image of the full simplex under (row sums, column sums, cost) is compact and
convex. Strict separation gives a dual certificate above every strict lower bound.
Normalization and compactness then give an exact certificate. -/

noncomputable section
open Finset
namespace FirstBatch.III

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]

def Coupling (p : Law X) (q : Law Y) (w : Law (X × Y)) : Prop :=
  w.map Prod.fst = p ∧ w.map Prod.snd = q

theorem Coupling.map (v : Law T) (x : T → X) (y : T → Y) :
    Coupling (v.map x) (v.map y) (v.map fun i => (x i, y i)) := by
  simp [Coupling, Law.map_map]

theorem Coupling.mix {p p' : Law X} {q q' : Law Y} {w w' : Law (X × Y)}
    (h : Coupling p q w) (h' : Coupling p' q' w') (t : Prob) :
    Coupling (p.mix p' t) (q.mix q' t) (w.mix w' t) := by
  simp [Coupling, Law.map_mix, h.1, h.2, h'.1, h'.2]

theorem Coupling.fst_pos {p : Law X} {q : Law Y} {w : Law (X × Y)}
    (h : Coupling p q w) {z} (hz : 0 < w z) : 0 < p z.1 := by
  rw [← h.1]
  exact w.map_pos _ _ hz

theorem Coupling.snd_pos {p : Law X} {q : Law Y} {w : Law (X × Y)}
    (h : Coupling p q w) {z} (hz : 0 < w z) : 0 < q z.2 := by
  rw [← h.2]
  exact w.map_pos _ _ hz

theorem coupling_compact (p : Law X) (q : Law Y) :
    IsCompact {w | Coupling p q w} := by
  have h : {w | Coupling p q w} =
      {w : Law (X × Y) | (w.map Prod.fst : X → ℝ) = p} ∩
      {w : Law (X × Y) | (w.map Prod.snd : Y → ℝ) = q} := by
    ext w
    exact ⟨fun hw => by rw [Set.mem_inter_iff, Set.mem_setOf, Set.mem_setOf, hw.1, hw.2]
                        exact ⟨rfl, rfl⟩,
      fun hw => ⟨Law.ext (congrFun hw.1), Law.ext (congrFun hw.2)⟩⟩
  rw [h]
  exact ((isClosed_eq (Law.continuous_map _) continuous_const).inter
    (isClosed_eq (Law.continuous_map _) continuous_const)).isCompact

/-- A minimum over all nonnegative joint laws, with both margins fixed. -/
def transport (c : X × Y → ℝ) (p : Law X) (q : Law Y) : ℝ :=
  sInf ((fun w => Law.mean w c) '' {w | Coupling p q w})

theorem optimal (c : X × Y → ℝ) (p : Law X) (q : Law Y) :
    ∃ w, Coupling p q w ∧ w.mean c = transport c p q ∧
      ∀ w', Coupling p q w' → w.mean c ≤ w'.mean c := by
  have hne : {w | Coupling p q w}.Nonempty := ⟨p.prod q, by simp [Coupling]⟩
  obtain ⟨w, hw, hm⟩ := (coupling_compact p q).exists_isMinOn hne
    (Law.continuous_mean c).continuousOn
  refine ⟨w, hw, ?_, fun _ h => hm h⟩
  have hleast : IsLeast ((fun w => Law.mean w c) '' {w | Coupling p q w}) (w.mean c) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact hm hw'
  exact hleast.csInf_eq.symm

theorem transport_le (c : X × Y → ℝ) {p : Law X} {q : Law Y} {w : Law (X × Y)}
    (h : Coupling p q w) : transport c p q ≤ w.mean c := by
  obtain ⟨_, _, he, hm⟩ := optimal c p q
  exact he.ge.trans (hm _ h)

theorem transport_nonneg {c : X × Y → ℝ} (h : ∀ z, 0 ≤ c z) (p : Law X) (q : Law Y) :
    0 ≤ transport c p q := by
  obtain ⟨w, _, he, _⟩ := optimal c p q
  exact (w.mean_nonneg h).trans_eq he

theorem transport_mono {c c' : X × Y → ℝ} (h : ∀ z, c z ≤ c' z) (p : Law X) (q : Law Y) :
    transport c p q ≤ transport c' p q := by
  obtain ⟨w, hw, he, _⟩ := optimal c' p q
  exact (transport_le c hw).trans ((w.mean_mono h).trans_eq he)

theorem transport_mix (c : X × Y → ℝ) (p p' : Law X) (q q' : Law Y) (t : Prob) :
    transport c (p.mix p' t) (q.mix q' t) ≤
      (1 - t.val) * transport c p q + t.val * transport c p' q' := by
  obtain ⟨w, hw, he, _⟩ := optimal c p q
  obtain ⟨w', hw', he', _⟩ := optimal c p' q'
  simpa only [Law.mean_mix, he, he'] using transport_le c (hw.mix hw' t)

/-- The pointwise inequalities on transport potentials. -/
def Feasible (c : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ) : Prop :=
  ∀ x y, f x + g y ≤ c (x,y)

def Tight (c : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ) : Prop :=
  Feasible c f g ∧ ∀ y, ∃ x, f x + g y = c (x,y)

theorem weak_dual {c : X × Y → ℝ} {f : X → ℝ} {g : Y → ℝ}
    (h : Feasible c f g) (p : Law X) (q : Law Y) :
    p.mean f + q.mean g ≤ transport c p q := by
  obtain ⟨w, hw, he, _⟩ := optimal c p q
  rw [← he, ← hw.1, ← hw.2, Law.mean_map, Law.mean_map, ← Law.mean_add]
  exact w.mean_mono fun z => h _ _

private abbrev Margins (X Y : Type) := (X → ℝ) × (Y → ℝ) × ℝ

private def margins (c : X × Y → ℝ) (w : Law (X × Y)) : Margins X Y :=
  (w.map Prod.fst, w.map Prod.snd, w.mean c)

private theorem convex_margins (c : X × Y → ℝ) : Convex ℝ (Set.range (margins c)) := by
  rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ a b ha hb hab
  let t : Prob := ⟨b, hb, by linarith⟩
  have ht : 1 - t.val = a := by change 1 - b = a; linarith
  refine ⟨w.mix w' t, ?_⟩
  simp only [margins, Law.map_mix, Law.mean_mix, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, ht]
  ext i <;> simp only [Law.mix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht] <;> rfl

private theorem compact_margins (c : X × Y → ℝ) : IsCompact (Set.range (margins c)) :=
  isCompact_range ((Law.continuous_map Prod.fst).prodMk
    ((Law.continuous_map Prod.snd).prodMk (Law.continuous_mean c)))

private theorem split_linear (L : Margins X Y →L[ℝ] ℝ) (p : Law X) (q : Law Y) (s : ℝ) :
    L (p,q,s) =
      p.mean (fun x => L (Law.point x,0,0)) +
      q.mean (fun y => L (0,Law.point y,0)) + s * L (0,0,1) := by
  classical
  have hp : (∑ x, p x • ((Law.point x,0,0) : Margins X Y)) =
      ((p,0,0) : Margins X Y) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, sum_apply, Law.point_apply]
  have hq : (∑ y, q y • ((0,Law.point y,0) : Margins X Y)) =
      ((0,q,0) : Margins X Y) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, sum_apply, Law.point_apply]
  have h : ((p,q,s) : Margins X Y) =
      (∑ x, p x • ((Law.point x,0,0) : Margins X Y)) +
      (∑ y, q y • ((0,Law.point y,0) : Margins X Y)) +
      s • ((0,0,1) : Margins X Y) := by
    rw [hp, hq]
    simp
  rw [h]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, Law.mean]

/-- Separation of the strictly suboptimal point from the compact image of the simplex. -/
theorem dual_above {c : X × Y → ℝ} {p : Law X} {q : Law Y} {s : ℝ}
    (hs : s < transport c p q) :
    ∃ f g, Feasible c f g ∧ s < p.mean f + q.mean g := by
  have hmem : ((p,q,s) : Margins X Y) ∉ Set.range (margins c) := by
    rintro ⟨w, hw⟩
    obtain ⟨hx, hy, hz⟩ := Prod.mk.inj hw |>.imp_right Prod.mk.inj
    have hc : Coupling p q w :=
      ⟨Law.ext (congrFun hx), Law.ext (congrFun hy)⟩
    exact (not_le_of_gt hs) ((transport_le c hc).trans_eq hz)
  obtain ⟨L, u, hlo, hhi⟩ := geometric_hahn_banach_point_closed
    (convex_margins c) (compact_margins c).isClosed hmem
  let a : X → ℝ := fun x => L (Law.point x,0,0)
  let b : Y → ℝ := fun y => L (0,Law.point y,0)
  let k := L (0,0,1)
  rw [split_linear] at hlo
  change p.mean a + q.mean b + s * k < u at hlo
  obtain ⟨w, hw, he, _⟩ := optimal c p q
  have htop := hhi _ ⟨w, rfl⟩
  rw [margins, hw.1, hw.2, split_linear, he] at htop
  change u < p.mean a + q.mean b + transport c p q * k at htop
  have hk : 0 < k := by
    apply lt_of_not_ge
    intro hn
    have hmul := mul_le_mul_of_nonpos_right hs.le hn
    linarith only [hlo, htop, hmul]
  refine ⟨fun x => k⁻¹ * (u - a x), fun y => k⁻¹ * (0 - b y), ?_, ?_⟩
  · intro x y
    have ht := hhi _ ⟨Law.point (x,y), rfl⟩
    rw [margins, Law.map_point, Law.map_point, Law.mean_point, split_linear,
      Law.mean_point, Law.mean_point] at ht
    change u < a x + b y + c (x,y) * k at ht
    rw [← mul_add, ← div_eq_inv_mul, div_le_iff₀ hk]
    linarith
  · rw [Law.mean_mul, Law.mean_mul, Law.mean_sub, Law.mean_sub, Law.mean_const,
      Law.mean_const, ← mul_add, ← div_eq_inv_mul, lt_div_iff₀ hk]
    linarith

omit [Fintype Y] in
/-- Tighten every column, including columns of zero mass. -/
theorem tighten {c : X × Y → ℝ} {f : X → ℝ} {g : Y → ℝ}
    [Nonempty X] (h : Feasible c f g) :
    ∃ g' : Y → ℝ, g ≤ g' ∧ Tight c f g' := by
  choose x _ hx using (fun y : Y => exists_min_image univ
    (fun i : X => c (i,y) - f i) univ_nonempty)
  refine ⟨fun y => c (x y,y) - f (x y), fun y => ?_, fun i y => ?_, fun y => ⟨x y, ?_⟩⟩
  · change g y ≤ c (x y,y) - f (x y)
    linarith [h (x y) y]
  · change f i + (c (x y,y) - f (x y)) ≤ c (i,y)
    linarith [hx y i (mem_univ i)]
  · ring

theorem transport_le_of_tight (c : X × Y → ℝ) (p : Law X) (q : Law Y) (s : ℝ)
    (h : ∀ f g, Tight c f g → p.mean f + q.mean g ≤ s) : transport c p q ≤ s := by
  obtain ⟨i, _⟩ := p.some_pos
  letI : Nonempty X := ⟨i⟩
  by_contra! hn
  obtain ⟨f, g, hg, hs⟩ := dual_above hn
  obtain ⟨g', hgg', ht⟩ := tighten hg
  exact (not_le_of_gt hs) ((add_le_add le_rfl (q.mean_mono hgg')).trans (h f g' ht))

private def box (X Y : Type) (m : ℝ) : Set ((X → ℝ) × (Y → ℝ)) :=
  Set.Icc ((fun _ => -m), (fun _ => 0)) ((fun _ => 0), (fun _ => m))

omit [Fintype X] [Fintype Y] in
private theorem compact_feasible (c : X × Y → ℝ) (m : ℝ) :
    IsCompact (box X Y m ∩ {z | Feasible c z.1 z.2}) := by
  have e : {z : (X → ℝ) × (Y → ℝ) | Feasible c z.1 z.2} =
      ⋂ x, ⋂ y, {z | z.1 x + z.2 y ≤ c (x,y)} := by
    ext
    simp only [Set.mem_iInter, Set.mem_setOf, Feasible]
  rw [e]
  refine isCompact_Icc.inter_right (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
  exact isClosed_le (((continuous_apply x).comp continuous_fst).add
    ((continuous_apply y).comp continuous_snd)) continuous_const

/-- Optimal duality, with a minimizing control path even at a treatment cell of mass zero. -/
theorem strong_dual {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    (p : Law X) (q : Law Y) :
    ∃ f g, Tight c f g ∧ p.mean f + q.mean g = transport c p q := by
  obtain ⟨i, _⟩ := p.some_pos
  obtain ⟨j, _⟩ := q.some_pos
  letI : Nonempty X := ⟨i⟩
  letI : Nonempty Y := ⟨j⟩
  obtain ⟨z, _, hm⟩ := exists_max_image univ c univ_nonempty
  let m := c z
  have hm0 : 0 ≤ m := hc z
  have hne : (box X Y m ∩ {z | Feasible c z.1 z.2}).Nonempty := by
    refine ⟨(0,0), ⟨⟨⟨fun _ => neg_nonpos.mpr hm0, le_rfl⟩,
      ⟨le_rfl, fun _ => hm0⟩⟩, ?_⟩⟩
    intro x y
    simpa using hc (x,y)
  let objective := fun z : (X → ℝ) × (Y → ℝ) => p.mean z.1 + q.mean z.2
  have hcont : Continuous objective := by
    unfold objective Law.mean
    exact (continuous_finset_sum _ fun x _ => continuous_const.mul
      ((continuous_apply x).comp continuous_fst)).add
      (continuous_finset_sum _ fun y _ => continuous_const.mul
        ((continuous_apply y).comp continuous_snd))
  obtain ⟨a, ha, hmax⟩ := (compact_feasible c m).exists_isMaxOn hne hcont.continuousOn
  obtain ⟨g', hg', ht⟩ := tighten ha.2
  refine ⟨a.1, g', ht, le_antisymm (weak_dual ht.1 p q) ?_⟩
  refine le_trans (b := objective a) ?_ (add_le_add le_rfl (q.mean_mono hg'))
  apply transport_le_of_tight
  intro f g h
  obtain ⟨x₀, _, hx⟩ := exists_max_image univ f univ_nonempty
  let u := fun x => max (-m) (f x - f x₀)
  let v := fun y => g y + f x₀
  have hu : ∀ x, u x ≤ 0 :=
    fun x => max_le (neg_nonpos.mpr hm0) (sub_nonpos.mpr (hx _ (mem_univ x)))
  have hv : ∀ y, v y ≤ m := by
    intro y
    unfold v m
    linarith [h.1 x₀ y, hm (x₀,y) (mem_univ _)]
  have hv0 : ∀ y, 0 ≤ v y := by
    intro y
    obtain ⟨x, hx'⟩ := h.2 y
    unfold v
    linarith [hc (x,y), hx x (mem_univ _)]
  have huv : Feasible c u v := by
    intro x y
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith [hv y, hc (x,y)]) (by unfold v; linarith [h.1 x y])
  have hb : (u,v) ∈ box X Y m ∩ {z | Feasible c z.1 z.2} :=
    ⟨⟨⟨fun _ => le_max_left _ _, hv0⟩, ⟨hu, hv⟩⟩, huv⟩
  calc
    _ = p.mean (fun x => f x - f x₀) + q.mean v := by
      unfold v
      rw [Law.mean_sub, Law.mean_add, Law.mean_const, Law.mean_const]
      ring
    _ ≤ objective (u,v) := add_le_add (p.mean_mono fun _ => le_max_right _ _) le_rfl
    _ ≤ _ := hmax hb

end FirstBatch.III
