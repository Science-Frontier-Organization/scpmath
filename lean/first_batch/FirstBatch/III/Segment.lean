import FirstBatch.III.Main
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Exact identified sets for a fixed public report (section 6) -/

noncomputable section
namespace FirstBatch.III
variable {d : ℕ}

abbrev Report (d : ℕ) := Fin d → Word d → ℝ

def Valid (D : Report d) := ∃ q, table q = D

def intervalClip (l u z : ℝ) : ℝ := max l (min u z)

theorem clip_mem {l u : ℝ} (h : l ≤ u) (z : ℝ) : intervalClip l u z ∈ Set.Icc l u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clip_eq {l u z : ℝ} (h : z ∈ Set.Icc l u) : intervalClip l u z = z := by
  rw [intervalClip, min_eq_right h.2, max_eq_right h.1]

theorem clip_lip (l u x y : ℝ) :
    |intervalClip l u x - intervalClip l u y| ≤ |x-y| := by
  simp only [intervalClip, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]

theorem continuous_clip (l u : ℝ) : Continuous (intervalClip l u) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem continuous_theta : Continuous (fun q : Law (Word d) => (θ q).val) :=
  (continuous_apply 1).comp (Law.continuous_map parity)

theorem continuous_report : Continuous (@table d) :=
  continuous_pi fun i => continuous_pi fun x => (Law.continuous_mass x).add
    (Law.continuous_mass (flip x i))

theorem compact_fiber (D : Report d) : IsCompact {q | table q = D} :=
  (isClosed_eq continuous_report continuous_const).isCompact

theorem theta_mix (p q : Law (Word d)) (t : Prob) :
    (θ (p.mix q t)).val = (1-t.val) * (θ p).val + t.val * (θ q).val := by
  simp only [θ, Law.map_mix, Law.mix_apply]

theorem report_mix {p q : Law (Word d)} {D : Report d} (hp : table p = D)
    (hq : table q = D) (t : Prob) : table (p.mix q t) = D := by
  funext i
  exact (table_mix (congrFun (hp.trans hq.symm) i) t).trans (congrFun hp i)

structure Ends (D : Report d) where
  lo : Law (Word d)
  hi : Law (Word d)
  left : table lo = D
  right : table hi = D
  bounds : ∀ q, table q = D → (θ q).val ∈ Set.Icc (θ lo).val (θ hi).val

def endpoints {D : Report d} (h : Valid D) : Ends D := by
  have hne : {q | table q = D}.Nonempty := h
  have hmin := (compact_fiber D).exists_isMinOn hne continuous_theta.continuousOn
  have hmax := (compact_fiber D).exists_isMaxOn hne continuous_theta.continuousOn
  exact ⟨hmin.choose,hmax.choose,hmin.choose_spec.1,hmax.choose_spec.1,
    fun _ hq => ⟨hmin.choose_spec.2 hq, hmax.choose_spec.2 hq⟩⟩

namespace Ends

variable {D : Report d} (e : Ends D)

def J := Set.Icc (θ e.lo).val (θ e.hi).val

theorem ordered : (θ e.lo).val ≤ (θ e.hi).val := (e.bounds _ e.left).2

theorem interpolate (z : ℝ) (hz : z ∈ e.J) :
    ∃ t : Prob, (θ (e.lo.mix e.hi t)).val = z := by
  rcases e.ordered.eq_or_lt with h | h
  · exact ⟨0, by rw [Law.mix_zero]; exact le_antisymm hz.1 (hz.2.trans_eq h.symm)⟩
  have hp := sub_pos.mpr h
  let t : Prob := ⟨(z - (θ e.lo).val) / ((θ e.hi).val - (θ e.lo).val),
    div_nonneg (sub_nonneg.mpr hz.1) hp.le,
    (div_le_iff₀ hp).mpr (by linarith [hz.2])⟩
  refine ⟨t, ?_⟩
  rw [theta_mix]
  have ht : t.val * ((θ e.hi).val - (θ e.lo).val) = z - (θ e.lo).val :=
    div_mul_cancel₀ _ hp.ne'
  linarith

/-- All and only the points of the closed interval occur. -/
theorem exact_interval :
    (fun q => (θ q).val) '' {q | table q = D} = e.J := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact e.bounds q hq
  · intro hz
    obtain ⟨t,ht⟩ := e.interpolate z hz
    exact ⟨e.lo.mix e.hi t, report_mix e.left e.right t, ht⟩

theorem between (hd : 1 ≤ d) (q : Law (Word d)) (hq : table q = D) :
    ∃ t : Prob, e.lo.mix e.hi t = q := by
  obtain ⟨t,ht⟩ := e.interpolate _ (e.bounds q hq)
  exact ⟨t,table_unique hd ((report_mix e.left e.right t).trans hq.symm) (Subtype.ext ht)⟩

theorem maximum (hd : 1 ≤ d) (c : Cost) (p : Law (Word d)) :
    IsGreatest ((F c p) '' {q | table q = D}) (max (F c p e.lo) (F c p e.hi)) := by
  constructor
  · rcases le_total (F c p e.lo) (F c p e.hi) with h | h
    · exact ⟨e.hi,e.right,(max_eq_right h).symm⟩
    · exact ⟨e.lo,e.left,(max_eq_left h).symm⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,rfl⟩ := e.between hd q hq
    refine (F_mix c p e.lo e.hi t).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (F c p e.lo) (F c p e.hi))
      (sub_nonneg.mpr t.2.2)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (F c p e.lo) (F c p e.hi)) t.2.1
    linarith

end Ends

/-- Nonnegative cells are the only constraint on the one free parameter. -/
theorem segment_formula (hd : 1 ≤ d) (q : Law (Word d)) (z : ℝ) :
    (∃ q', table q' = table q ∧ (θ q').val = z) ↔
      ∀ y, 0 ≤ q y + (z - (θ q).val) * (parityLaw d 1 y - parityLaw d 0 y) := by
  constructor
  · rintro ⟨q',he,rfl⟩ y
    rw [← table_shift hd he.symm y]
    linarith [q'.nonneg y]
  · intro h
    let q' := Law.ofFun (fun y => q y + (z - (θ q).val) *
      (parityLaw d 1 y - parityLaw d 0 y)) h (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp)
    have hs : Shift q q' (parityLaw d 0) (parityLaw d 1) (z - (θ q).val) := by
      intro y
      exact add_sub_cancel_left _ _
    have he : (θ q').val - (θ q).val = z - (θ q).val := by
      simpa [θ, parityLaw_parity hd, Law.point_apply] using hs.map parity 1
    exact ⟨q', (shift_table hs hd).symm, by linarith only [he]⟩

/-- Defined on public data alone and on arbitrary real estimates. -/
def project (D : Report d) (z : ℝ) : Law (Word d) := by
  classical
  exact if h : Valid D then
    let e := endpoints h
    let t := (e.interpolate _ (clip_mem e.ordered z)).choose
    e.lo.mix e.hi t
  else Law.point 0

theorem project_spec {D : Report d} (h : Valid D) (z : ℝ) :
    table (project D z) = D ∧ (θ (project D z)).val =
      intervalClip (θ (endpoints h).lo).val (θ (endpoints h).hi).val z := by
  classical
  unfold project
  rw [dif_pos h]
  let e := endpoints h
  exact ⟨report_mix e.left e.right _, (e.interpolate _ (clip_mem e.ordered z)).choose_spec⟩

theorem project_self (hd : 1 ≤ d) {D : Report d} {q} (h : table q = D) :
    project D (θ q).val = q := by
  let hv : Valid D := ⟨q,h⟩
  have hs := project_spec hv (θ q).val
  exact table_unique hd (hs.1.trans h.symm) (Subtype.ext
    (hs.2.trans (clip_eq ((endpoints hv).bounds _ h))))

theorem project_lip (hd : 1 ≤ d) (c : Cost) (p : Law (Word d)) {D : Report d}
    (hv : Valid D) (x y : ℝ) :
    |F c p (project D x) - F c p (project D y)| ≤ Λ d * |x-y| := by
  obtain ⟨hx,hx'⟩ := project_spec hv x
  obtain ⟨hy,hy'⟩ := project_spec hv y
  have hu := F_lipschitz hd c p (hy.trans hx.symm)
  rw [hx',hy'] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (clip_lip ..) (loss_nonneg _))

theorem project_error (hd : 1 ≤ d) (c : Cost) (p q : Law (Word d)) (z : ℝ) :
    |F c p (project (table q) z) - F c p q| ≤ Λ d * |z - (θ q).val| := by
  have h := project_lip hd c p (D := table q) ⟨q,rfl⟩ z (θ q).val
  rw [project_self hd (q := q) rfl] at h
  exact h

theorem project_continuous (hd : 1 ≤ d) (c : Cost) (p : Law (Word d)) {D : Report d}
    (hv : Valid D) : Continuous (fun z => F c p (project D z)) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (project_lip hd c p hv x y).trans (mul_le_of_le_one_left (abs_nonneg _) (loss_le_one _))

/-- The single transport program fixes the row sums and imposes the public tables
on the column sums. Each feasible solution is a joint probability table. -/
def program (c : Cost) (p : Law (Word d)) (D : Report d) : Set ℝ :=
  {v | ∃ w : Law (Word d × Word d), w.map Prod.fst = p ∧ table (w.map Prod.snd) = D ∧
    w.mean c.fare = v}

theorem exact_range (hd : 1 ≤ d) (c : Cost) (p : Law (Word d)) {D : Report d}
    (hv : Valid D) :
    ∃ m, IsLeast (program c p D) m ∧
      (F c p) '' {q | table q = D} =
        Set.Icc m (max (F c p (endpoints hv).lo) (F c p (endpoints hv).hi)) := by
  let f := fun z => F c p (project D z)
  have hf : Continuous f := project_continuous hd c p hv
  obtain ⟨q,hq,hm⟩ := (compact_fiber D).exists_isMinOn (show {q | table q = D}.Nonempty from hv)
    (hf.comp continuous_theta).continuousOn
  have low (u) (hu : table u = D) : F c p q ≤ F c p u := by
    have h : f (θ q).val ≤ f (θ u).val := hm hu
    rwa [show f (θ q).val = _ from congrArg (F c p) (project_self hd hq),
      show f (θ u).val = _ from congrArg (F c p) (project_self hd hu)] at h
  have hmax := (endpoints hv).maximum hd c p
  refine ⟨F c p q, ?_, ?_⟩
  · obtain ⟨w,hw,he,_⟩ := optimal c.fare p q
    refine ⟨⟨w,hw.1, by rw [hw.2]; exact hq, he⟩, ?_⟩
    rintro _ ⟨v,hx,hy,rfl⟩
    exact (low _ hy).trans (transport_le c.fare (show Coupling p (v.map Prod.snd) v from ⟨hx,rfl⟩))
  · ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨low _ hu,hmax.2 ⟨u,hu,rfl⟩⟩
    · intro hz
      obtain ⟨u,hu,he⟩ := hmax.1
      have he' : z ∈ Set.Icc (f (θ q).val) (f (θ u).val) := by
        unfold f
        rw [project_self hd hq, project_self hd hu, he]
        exact hz
      obtain ⟨t,ht⟩ := intermediate_value_univ _ _ hf he'
      exact ⟨_,(project_spec hv t).1,ht⟩

end FirstBatch.III
