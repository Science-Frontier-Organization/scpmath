import FirstBatch.III.LocalTables
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Section 3.2, fractional entries and extreme points

Here the four tetrahedron inequalities on a line are written as nonnegativity
of the four cells of its binary joint law. A line is either a row or a column. -/

noncomputable section
open Finset
namespace FirstBatch.III.Perturb
open Local

abbrev Triple := Axis → ℝ
abbrev Array3 := Axis → Axis → ℝ

def polytope : Set Array3 :=
  {A | (∀ i, valid (A i)) ∧ ∀ j, valid (fun i => A i j)}

def line (A : Array3) : Face → Triple := Sum.elim A (fun j i => A i j)

def Fractional (x : ℝ) : Prop := 0 < x ∧ x < 1

def support (f : Triple) := by
  classical
  exact univ.filter (fun i => Fractional (f i))

def degree (f : Triple) := (support f).card

def tight (f : Triple) := univ.filter fun x => cells f x = 0

def fixedOnes (f : Triple) := univ.filter fun i => f i = 1

variable {f : Triple} {A : Array3}

theorem valid_line (h : A ∈ polytope) (v : Face) : valid (line A v) := by
  cases v with
  | inl i => exact h.1 i
  | inr j => exact h.2 j

theorem mem_support (f : Triple) (i : Axis) : i ∈ support f ↔ Fractional (f i) := by
  classical
  simp [support]

theorem rotated (hf : valid f) (i : Axis) :
    f (i+2) ∈ interval (f i) (f (i+1)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (interval_iff ..).mp hf
  rw [interval_iff]
  rcases axis_cases i with rfl | rfl | rfl
  · exact ⟨h₁,h₂,h₃,h₄⟩
  · change f 1 - f 2 ≤ f 0 ∧ f 2 - f 1 ≤ f 0 ∧ f 0 ≤ f 1 + f 2 ∧ f 0 ≤ 2 - f 1 - f 2
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · change f 2 - f 0 ≤ f 1 ∧ f 0 - f 2 ≤ f 1 ∧ f 1 ≤ f 2 + f 0 ∧ f 1 ≤ 2 - f 2 - f 0
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem entry_bounds (hf : valid f) (i : Axis) : 0 ≤ f i ∧ f i ≤ 1 := by
  have h := interval_bounds (rotated hf (i+1))
  rwa [(show ∀ j : Axis, j+1+2 = j by decide) i] at h

theorem fixed_of_not_fractional (hf : valid f) {i : Axis} (hi : ¬Fractional (f i)) :
    f i = 0 ∨ f i = 1 := by
  obtain ⟨hl,hu⟩ := entry_bounds hf i
  exact or_iff_not_imp_left.mpr fun h => by
    exact le_antisymm hu (not_lt.mp fun h' => hi ⟨lt_of_le_of_ne hl (Ne.symm h),h'⟩)

/-- At a degree-two vertex the fixed bit forces equality or complementation.
The same implications hold even if the two other entries are fixed. -/
theorem degree_two_relations (hf : valid f) (i : Axis) :
    (f i = 0 → f (i+1) = f (i+2)) ∧ (f i = 1 → f (i+1) + f (i+2) = 1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (interval_iff ..).mp (rotated hf i)
  exact ⟨fun _ => by linarith,fun _ => by linarith⟩

theorem next_edge (hf : valid f) {i : Axis} (hi : Fractional (f i)) :
    ∃ j, j ≠ i ∧ Fractional (f j) := by
  by_contra! hn
  have h₁ := fixed_of_not_fractional hf (hn (i+1) ((show ∀ j : Axis, j+1 ≠ j by decide) i))
  have h₂ := fixed_of_not_fractional hf (hn (i+2) ((show ∀ j : Axis, j+2 ≠ j by decide) i))
  obtain ⟨a,b,c,d⟩ := (interval_iff ..).mp (rotated hf i)
  obtain ⟨hl,hu⟩ := hi
  rcases h₁ with h|h <;> rcases h₂ with h'|h' <;> linarith

theorem degree_one_impossible (hf : valid f) : degree f ≠ 1 := by
  intro h
  obtain ⟨i, he⟩ := card_eq_one.mp h
  have hi := (mem_support f i).mp (by simp [he])
  obtain ⟨j,hj,hj'⟩ := next_edge hf hi
  exact hj (mem_singleton.mp (he ▸ (mem_support f j).mpr hj'))

theorem degree_le (f : Triple) : degree f ≤ 3 :=
  card_le_univ (support f)

theorem degree_two (hf : valid f) (hd : degree f = 2) :
    ∃ i : Axis, Fractional (f (i+1)) ∧ Fractional (f (i+2)) ∧
      ((f i = 0 ∧ f (i+1) = f (i+2)) ∨
       (f i = 1 ∧ f (i+1) + f (i+2) = 1)) := by
  obtain ⟨j,k,hjk,he⟩ := card_eq_two.mp hd
  obtain ⟨i,h⟩ := (show ∀ j k : Axis, j ≠ k → ∃ i : Axis,
    (i+1 = j ∧ i+2 = k) ∨ (i+1 = k ∧ i+2 = j) by decide) j k hjk
  have hj : Fractional (f j) := (mem_support f j).mp (by simp [he])
  have hk : Fractional (f k) := (mem_support f k).mp (by simp [he])
  have h₁ : Fractional (f (i+1)) ∧ Fractional (f (i+2)) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  have hi : ¬ Fractional (f i) := by
    rw [← mem_support,he]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  refine ⟨i,h₁.1,h₁.2,?_⟩
  rcases fixed_of_not_fractional hf hi with h0|h1
  · exact Or.inl ⟨h0,(degree_two_relations hf i).1 h0⟩
  · exact Or.inr ⟨h1,(degree_two_relations hf i).2 h1⟩

/-- Two distinct tight facets force some entry to be a fixed bit. -/
theorem two_tight {x y : Pair} (hxy : x ≠ y) (hx : cells f x = 0) (hy : cells f y = 0) :
    ∃ i, f i = 0 ∨ f i = 1 := by
  obtain ⟨i,hi⟩ := (show ∀ x y : Pair, x ≠ y → ∃ i, alt i x = y by decide) x y hxy
  have h := cells_pair f x i
  rw [hi,hx,hy] at h
  refine ⟨i,?_⟩
  split at h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem degree_three (hd : degree f = 3) : (tight f).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hn
  obtain ⟨i,hi⟩ := two_tight (f := f) hn (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have he := eq_univ_of_card (support f) (show (support f).card = Fintype.card Axis from hd)
  obtain ⟨hl,hu⟩ := (mem_support f i).mp (by simp [he])
  rcases hi with h|h <;> linarith

/-! ## Perturbation of a representing mixture -/

def vertex (z : Pattern) : Array3 := fun i j => bitMass (read j (row z i))

def average (w : Law Pattern) : Array3 := fun i j => w.mean fun z => vertex z i j

theorem average_row (w : Law Pattern) (i : Axis) :
    means (w.map (fun z => row z i)) = average w i := by
  funext j
  rw [means,Law.mean_map]
  rfl

theorem average_col (w : Law Pattern) (j : Axis) :
    means (w.map (fun z => col z j)) = fun i => average w i j := by
  funext i
  simp only [means,Law.mean_map,average,vertex,transpose]

theorem average_mem (w : Law Pattern) : average w ∈ polytope :=
  ⟨fun i => by rw [← average_row]; exact valid_means _,
   fun j => by rw [← average_col]; exact valid_means _⟩

theorem represented (hA : A ∈ polytope) : ∃ w, average w = A := by
  obtain ⟨w, hw, _⟩ := kimura A hA.1 hA.2
  exact ⟨w, funext fun i => (average_row w i).symm.trans (hw i)⟩

/-- Transfer a signed amount to one supported pattern, taking the same
amount proportionately from the whole law. -/
private def transfer (w : Law Pattern) (z : Pattern) (s : ℝ)
    (hl : -w z ≤ s) (hu : s ≤ w z) : Law Pattern :=
  Law.ofFun (fun x => (1-s) * w x + s * Law.point z x) (by
    intro x
    change 0 ≤ (1-s) * w x + s * Law.point z x
    rw [Law.point_apply]
    by_cases hx : z = x
    · subst x
      rw [if_pos rfl,mul_one]
      have h := mul_nonneg (show 0 ≤ w z + s by linarith) (sub_nonneg.mpr (w.le_one z))
      nlinarith [sq_nonneg (w z)]
    · rw [if_neg hx,mul_zero,add_zero]
      exact mul_nonneg (sub_nonneg.mpr (hu.trans (w.le_one z))) (w.nonneg x)) (by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Law.total, Law.total]
    ring)

private theorem transfer_mean (w : Law Pattern) (z : Pattern) (s : ℝ)
    (hl : -w z ≤ s) (hu : s ≤ w z) (g : Pattern → ℝ) :
    (transfer w z s hl hu).mean g = (1-s) * w.mean g + s * g z := by
  calc
    _ = (1-s) * w.mean g + s * (Law.point z).mean g := by
      change (∑ x, ((1-s) * w x + s * Law.point z x) * g x) = _
      simp only [Law.mean, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    _ = _ := by rw [Law.mean_point]

/-- A displacement feasible in both directions, on the entire segment. -/
def TwoSided (A V : Array3) : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → A + t • V ∈ polytope

variable {V : Array3}

theorem TwoSided.ends (h : TwoSided A V) : A + V ∈ polytope ∧ A - V ∈ polytope := by
  constructor
  · simpa using h 1 (by norm_num)
  · simpa [sub_eq_add_neg] using h (-1) (by norm_num)

theorem TwoSided.frozen (h : TwoSided A V) (i j : Axis) (hij : ¬Fractional (A i j)) :
    V i j = 0 := by
  obtain ⟨hp,hm⟩ := h.ends
  have a := entry_bounds (hp.1 i) j
  have b := entry_bounds (hm.1 i) j
  simp only [Pi.add_apply, Pi.sub_apply] at a b
  by_contra ne
  exact hij ⟨by rcases lt_or_gt_of_ne ne with h'|h' <;> linarith,
    by rcases lt_or_gt_of_ne ne with h'|h' <;> linarith⟩

/-- The same two-sided displacement moves every fractional entry and
keeps every fixed bit unchanged. -/
theorem perturbation (hA : A ∈ polytope) :
    ∃ V, TwoSided A V ∧ ∀ i j, V i j ≠ 0 ↔ Fractional (A i j) := by
  obtain ⟨w,rfl⟩ := represented hA
  obtain ⟨z,hz⟩ := w.some_pos
  let V := w z • (vertex z - average w)
  have hV : TwoSided (average w) V := by
    intro t ht
    have hl : -w z ≤ t * w z := by
      simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right ht.1 hz.le
    have hu : t * w z ≤ w z := mul_le_of_le_one_left hz.le ht.2
    have he : average w + t • V = average (transfer w z (t*w z) hl hu) := by
      funext i j
      simp only [V,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,average,transfer_mean]
      ring
    rw [he]
    exact average_mem _
  refine ⟨V,hV,fun i j => ⟨fun hn => by_contra fun h => hn (hV.frozen i j h), ?_⟩⟩
  rintro ⟨hl,hu⟩
  change w z * (vertex z i j - average w i j) ≠ 0
  apply mul_ne_zero hz.ne'
  apply sub_ne_zero.mpr
  unfold vertex bitMass
  split
  · exact ne_of_gt hu
  · exact ne_of_lt hl

theorem nonzero_perturbation (hA : A ∈ polytope) (h : ∃ i j, Fractional (A i j)) :
    ∃ V : Array3, V ≠ 0 ∧ A + V ∈ polytope ∧ A - V ∈ polytope ∧ TwoSided A V := by
  obtain ⟨V,hV,hs⟩ := perturbation hA
  obtain ⟨i,j,hij⟩ := h
  exact ⟨V,fun he => (hs i j).mpr hij (by rw [he]; rfl), hV.ends.1,hV.ends.2,hV⟩

theorem extreme_integral (h : A ∈ polytope.extremePoints ℝ) :
    ∀ i j, A i j = 0 ∨ A i j = 1 := by
  intro i j
  apply fixed_of_not_fractional (h.1.1 i)
  intro hij
  obtain ⟨V,hn,hp,hm,_⟩ := nonzero_perturbation h.1 ⟨i,j,hij⟩
  have hs : A ∈ openSegment ℝ (A+V) (A-V) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext k l
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  exact hn (add_left_cancel ((h.2 hp hm hs).1.trans (add_zero A).symm))

theorem extreme_iff :
    A ∈ polytope.extremePoints ℝ ↔ A ∈ polytope ∧ ∀ i j, A i j = 0 ∨ A i j = 1 := by
  refine ⟨fun h => ⟨h.1,extreme_integral h⟩,?_⟩
  rintro ⟨hA,h⟩
  apply mem_extremePoints_iff_left.mpr
  refine ⟨hA,?_⟩
  rintro B hB C hC ⟨s,t,hs,ht,he,hsum⟩
  funext i j
  have e := congrFun (congrFun hsum i) j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
  obtain ⟨b₀,b₁⟩ := entry_bounds (hB.1 i) j
  obtain ⟨c₀,c₁⟩ := entry_bounds (hC.1 i) j
  rcases h i j with h₀|h₁
  · rw [h₀]
    exact le_antisymm (le_of_not_gt fun hb => by
      linarith [mul_pos hs hb,mul_nonneg ht.le c₀]) b₀
  · rw [h₁]
    exact le_antisymm b₁ (le_of_not_gt fun hb => by
      linarith [mul_lt_of_lt_one_right hs hb,mul_le_of_le_one_right ht.le c₁])

/-! ## Tight equations and the incidence count -/

theorem line_add (A B : Array3) (v : Face) :
    line (A+B) v = line A v + line B v := by cases v <;> rfl

theorem line_sub (A B : Array3) (v : Face) :
    line (A-B) v = line A v - line B v := by cases v <;> rfl

theorem cells_sum (f g : Triple) (x : Pair) :
    cells (f+g) x + cells (f-g) x = 2 * cells f x := by
  simp only [cells,Pi.add_apply,Pi.sub_apply]
  split_ifs <;> ring

theorem TwoSided.preserves (h : TwoSided A V) (v : Face) {x : Pair}
    (hx : x ∈ tight (line A v)) :
    x ∈ tight (line (A+V) v) ∧ x ∈ tight (line (A-V) v) := by
  have hp := (valid_iff _).mp (valid_line h.ends.1 v) x
  have hm := (valid_iff _).mp (valid_line h.ends.2 v) x
  have hs := cells_sum (line A v) (line V v) x
  rw [← line_add, ← line_sub, (mem_filter.mp hx).2] at hs
  exact ⟨mem_filter.mpr ⟨mem_univ _,by linarith⟩, mem_filter.mpr ⟨mem_univ _,by linarith⟩⟩

theorem TwoSided.frozen_line (h : TwoSided A V) (v : Face) (i : Axis)
    (hi : ¬Fractional (line A v i)) : line V v i = 0 := by
  cases v with
  | inl j => exact h.frozen j i hi
  | inr j => exact h.frozen i j hi

/-- Across each degree-two vertex a feasible perturbation has the same
sign at a fixed zero and reverses sign at a fixed one. -/
theorem TwoSided.sign (h : TwoSided A V) (v : Face) (i : Axis) :
    (line A v i = 0 → line V v (i+1) = line V v (i+2)) ∧
    (line A v i = 1 → line V v (i+1) = -line V v (i+2)) := by
  have h₀ := degree_two_relations (valid_line (by simpa using h 0 (by norm_num)) v) i
  have h₁ := degree_two_relations (valid_line h.ends.1 v) i
  rw [line_add] at h₁
  simp only [Pi.add_apply] at h₁
  constructor
  · intro hi
    have hz := h.frozen_line v i (by simp [Fractional,hi])
    linarith only [h₀.1 hi,h₁.1 (by rw [hi,hz,add_zero])]
  · intro hi
    have hz := h.frozen_line v i (by simp [Fractional,hi])
    linarith only [h₀.2 hi,h₁.2 (by rw [hi,hz,add_zero])]

def edges (A : Array3) : Finset (Axis × Axis) := by
  classical
  exact univ.filter (fun ij => Fractional (A ij.1 ij.2))

def incident (A : Array3) := univ.filter (fun v => 0 < degree (line A v))

private theorem twice (A : Array3) (P : ℝ → Prop) [DecidablePred P] :
    (∑ v : Face, (univ.filter fun i => P (line A v i)).card) =
      2 * (univ.filter fun ij : Axis × Axis => P (A ij.1 ij.2)).card := by
  simp only [Fintype.sum_sum_type,line,Sum.elim_inl,Sum.elim_inr,card_filter,
    Fintype.sum_prod_type,two_mul]
  exact congrArg (_ + ·) sum_comm

theorem degree_sum (A : Array3) :
    (∑ v, degree (line A v)) = 2 * (edges A).card := by
  classical
  exact twice A Fractional

/-- In the presence of a degree-three vertex, the fractional edges
strictly outnumber the incident vertices. -/
theorem more_edges (hA : A ∈ polytope) (h : ∃ v, degree (line A v) = 3) :
    (incident A).card < (edges A).card := by
  have hc : 2 * (incident A).card < ∑ v, degree (line A v) := by
    rw [incident,card_filter,mul_sum]
    refine sum_lt_sum (fun v _ => ?_) ?_
    · have hn := degree_one_impossible (valid_line hA v)
      split <;> omega
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,mem_univ _,by rw [hv]; decide⟩
  rw [degree_sum] at hc
  omega

/-! ## Parity of the complementations -/

def complementations (A : Array3) :=
  univ.filter fun v => degree (line A v) = 2 ∧ (fixedOnes (line A v)).card = 1

theorem degree_zero_even (hf : valid f) (hz : degree f = 0) : Even (fixedOnes f).card := by
  have h (i : Axis) : f i = 0 ∨ f i = 1 :=
    fixed_of_not_fractional hf (fun hi => by
      have hm := (mem_support f i).mpr hi
      rw [card_eq_zero.mp hz] at hm
      simp at hm)
  obtain ⟨a,b,c,d⟩ := (interval_iff ..).mp hf
  rw [fixedOnes,card_filter,Fin.sum_univ_three]
  rcases h 0 with h₀|h₀ <;> rcases h 1 with h₁|h₁ <;> rcases h 2 with h₂|h₂ <;>
    first | linarith | norm_num [h₀,h₁,h₂,Nat.even_iff]

theorem fixedOnes_bound (f : Triple) : (fixedOnes f).card + degree f ≤ 3 := by
  have hd : Disjoint (fixedOnes f) (support f) := by
    apply disjoint_left.mpr
    intro i hi hs
    exact (mem_support f i |>.mp hs).2.ne (mem_filter.mp hi).2
  rw [degree, ← card_union_of_disjoint hd]
  exact card_le_univ _

theorem odd_iff_complement (hf : valid f) (hd : degree f ≤ 2) :
    Odd (fixedOnes f).card ↔ degree f = 2 ∧ (fixedOnes f).card = 1 := by
  have hn := degree_one_impossible hf
  rcases (show degree f = 0 ∨ degree f = 2 by omega) with hz|hz
  · simp [hz,Nat.not_odd_iff_even.mpr (degree_zero_even hf hz)]
  · have hb := fixedOnes_bound f
    rw [Nat.odd_iff]
    omega

theorem even_complementations (hA : A ∈ polytope)
    (hd : ∀ v, degree (line A v) ≤ 2) : Even (complementations A).card := by
  have he : Even (∑ v, (fixedOnes (line A v)).card) := by
    unfold fixedOnes
    rw [twice A (fun x => x = 1)]
    exact even_two_mul _
  rw [even_sum_iff_even_card_odd] at he
  have hEq : (univ.filter fun v => Odd (fixedOnes (line A v)).card) = complementations A := by
    ext v
    simp only [complementations,mem_filter,odd_iff_complement (valid_line hA v) (hd v)]
  exact hEq ▸ he

/-! ## The fractional graph in the absence of degree three -/

/-- A simple alternating cycle, specified by distinct row and column
lists. Row `r i` meets the successive columns `c i` and `c (i+1)`,
where addition on `Fin k` wraps around. The equivalence accounts for
every fractional edge, including the absence of any further component. -/
def Cycle {k : ℕ} [NeZero k] (A : Array3) (r c : Fin k → Axis) : Prop :=
  Function.Injective r ∧ Function.Injective c ∧
  ∀ i j, Fractional (A i j) ↔ ∃ t, i = r t ∧ (j = c t ∨ j = c (t+1))

def SingleCycle (A : Array3) : Prop :=
  (∃ r c : Fin 2 → Axis, Cycle A r c) ∨ (∃ r c : Fin 3 → Axis, Cycle A r c)

private theorem two_only (hd : degree f ≤ 2) {i j : Axis} (hne : i ≠ j)
    (hi : Fractional (f i)) (hj : Fractional (f j)) (k : Axis) :
    Fractional (f k) ↔ k = i ∨ k = j := by
  have he : ({i,j} : Finset Axis) = support f := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_support,hi,hj]
    · simpa [hne,degree] using hd
  rw [← mem_support, ← he, mem_insert, mem_singleton]

private theorem injective_two {i j : Axis} (h : i ≠ j) :
    Function.Injective (![i,j] : Fin 2 → Axis) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]

private theorem injective_three {i j k : Axis} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    Function.Injective (![i,j,k] : Fin 3 → Axis) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [h,h',h'',Ne.symm h,Ne.symm h',Ne.symm h'']

private theorem rows_two (i j x y u v : Axis) :
    (∃ t : Fin 2, i = ![x,y] t ∧ (j = ![u,v] t ∨ j = ![u,v] (t+1))) ↔
      (i = x ∨ i = y) ∧ (j = u ∨ j = v) := by
  constructor
  · rintro ⟨t,h,g⟩
    rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) t with rfl|rfl
    · exact ⟨Or.inl h,g⟩
    · exact ⟨Or.inr h,g.symm⟩
  · rintro ⟨h|h,g⟩
    · exact ⟨0,h,g⟩
    · exact ⟨1,h,g.symm⟩

private theorem rows_three (i j x y z u v w : Axis) :
    (∃ t : Fin 3, i = ![x,y,z] t ∧ (j = ![u,v,w] t ∨ j = ![u,v,w] (t+1))) ↔
      (i = x ∧ (j = u ∨ j = v)) ∨ (i = y ∧ (j = v ∨ j = w)) ∨
        (i = z ∧ (j = w ∨ j = u)) := by
  constructor
  · rintro ⟨t,h,g⟩
    rcases axis_cases t with rfl|rfl|rfl
    · exact Or.inl ⟨h,g⟩
    · exact Or.inr (Or.inl ⟨h,g⟩)
    · exact Or.inr (Or.inr ⟨h,g⟩)
  · rintro (⟨h,g⟩|⟨h,g⟩|⟨h,g⟩)
    · exact ⟨0,h,g⟩
    · exact ⟨1,h,g⟩
    · exact ⟨2,h,g⟩

private theorem exhaust : ∀ x y z i : Axis, x ≠ y → x ≠ z → y ≠ z →
    i = x ∨ i = y ∨ i = z := by decide

private theorem row_two (hd : ∀ v, degree (line A v) ≤ 2) {i j k : Axis} (h : j ≠ k)
    (a : Fractional (A i j)) (b : Fractional (A i k)) (l : Axis) :
    Fractional (A i l) ↔ l = j ∨ l = k :=
  two_only (f := A i) (hd (.inl i)) h a b l

private theorem col_two (hd : ∀ v, degree (line A v) ≤ 2) {i j k : Axis} (h : i ≠ j)
    (a : Fractional (A i k)) (b : Fractional (A j k)) (l : Axis) :
    Fractional (A l k) ↔ l = i ∨ l = j :=
  two_only (f := fun u => A u k) (hd (.inr k)) h a b l

private theorem square (hA : A ∈ polytope) (hd : ∀ v, degree (line A v) ≤ 2)
    {x y u v : Axis} (hx : x ≠ y) (hu : u ≠ v)
    (hxu : Fractional (A x u)) (hxv : Fractional (A x v))
    (hyu : Fractional (A y u)) (hyv : Fractional (A y v)) :
    Cycle A ![x,y] ![u,v] := by
  refine ⟨injective_two hx,injective_two hu,fun i j => ?_⟩
  rw [rows_two]
  by_cases hi : i = x ∨ i = y
  · rw [and_iff_right hi]
    rcases hi with rfl|rfl
    · exact row_two hd hu hxu hxv _
    · exact row_two hd hu hyu hyv _
  · have hk (k : Axis) (h : Fractional (A i k)) : u ≠ k ∧ v ≠ k := by
      constructor
      · intro e
        subst k
        exact hi ((col_two hd hx hxu hyu _).mp h)
      · intro e
        subst k
        exact hi ((col_two hd hx hxv hyv _).mp h)
    refine ⟨fun h => False.elim ?_,fun h => False.elim (hi h.1)⟩
    obtain ⟨k,hne,hik⟩ := next_edge (hA.1 i) h
    obtain ⟨a,b⟩ := hk j h
    obtain ⟨c,d⟩ := hk k hik
    exact (exhaust u v j k hu a b).elim (Ne.symm c) (fun h => h.elim (Ne.symm d) hne)

private theorem hexagon (hA : A ∈ polytope) (hd : ∀ v, degree (line A v) ≤ 2)
    {x y z u v : Axis} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hu : u ≠ v)
    (hxu : Fractional (A x u)) (hxv : Fractional (A x v))
    (hyv : Fractional (A y v)) (hzu : Fractional (A z u)) :
    ∃ w, Cycle A ![x,y,z] ![u,v,w] := by
  obtain ⟨w,hw,hyw⟩ := next_edge (hA.1 y) hyv
  have huw : u ≠ w := by
    intro he
    subst w
    exact ((col_two hd hxz hxu hzu y).mp hyw).elim (Ne.symm hxy) hyz
  obtain ⟨i,hi,hiw⟩ := next_edge (hA.2 w) hyw
  have hix : i ≠ x := by
    intro he
    subst i
    exact ((row_two hd hu hxu hxv w).mp hiw).elim (Ne.symm huw) hw
  have hiz := ((exhaust x y z i hxy hxz hyz).resolve_left hix).resolve_left hi
  subst i
  refine ⟨w,injective_three hxy hxz hyz,injective_three hu huw (Ne.symm hw),fun i j => ?_⟩
  rw [rows_three]
  rcases exhaust x y z i hxy hxz hyz with rfl|rfl|rfl
  · simpa [hxy,hxz] using row_two hd hu hxu hxv j
  · simpa [Ne.symm hxy,hyz] using row_two hd (Ne.symm hw) hyv hyw j
  · simpa [Ne.symm hxz,Ne.symm hyz] using row_two hd (Ne.symm huw) hiw hzu j

/-- With no vertex of degree three, a nonempty fractional graph is one
cycle of length four or six. -/
theorem single_cycle (hA : A ∈ polytope) (hd : ∀ v, degree (line A v) ≤ 2)
    (hn : ∃ i j, Fractional (A i j)) : SingleCycle A := by
  obtain ⟨x,u,hxu⟩ := hn
  obtain ⟨v,hv,hxv⟩ := next_edge (hA.1 x) hxu
  obtain ⟨y,hy,hyv⟩ := next_edge (hA.2 v) hxv
  obtain ⟨z,hz,hzu⟩ := next_edge (hA.2 u) hxu
  by_cases h : y = z
  · subst z
    exact Or.inl ⟨_,_,square hA hd hy.symm hv.symm hxu hxv hzu hyv⟩
  · obtain ⟨w,hw⟩ := hexagon hA hd hy.symm hz.symm h hv.symm hxu hxv hyv hzu
    exact Or.inr ⟨_,_,hw⟩

/-- The two alternatives of the fractional graph argument, with a common
two-sided motion satisfying the tight equations in either case. -/
theorem fractional_matrix (hA : A ∈ polytope) (hn : ∃ i j, Fractional (A i j)) :
    ((incident A).card < (edges A).card ∨
      (SingleCycle A ∧ Even (complementations A).card)) ∧
    ∃ V, V ≠ 0 ∧ TwoSided A V ∧ (∀ i j, V i j ≠ 0 ↔ Fractional (A i j)) ∧
      ∀ v x, x ∈ tight (line A v) →
        x ∈ tight (line (A+V) v) ∧ x ∈ tight (line (A-V) v) := by
  constructor
  · by_cases h : ∃ v, degree (line A v) = 3
    · exact Or.inl (more_edges hA h)
    · have hd (v : Face) : degree (line A v) ≤ 2 := by
        have hl := degree_le (line A v)
        have ht : degree (line A v) ≠ 3 := fun he => h ⟨v,he⟩
        omega
      exact Or.inr ⟨single_cycle hA hd hn,even_complementations hA hd⟩
  · obtain ⟨V,hV,hs⟩ := perturbation hA
    obtain ⟨i,j,hij⟩ := hn
    exact ⟨V,fun he => (hs i j).mpr hij (by rw [he]; rfl), hV, hs,
      fun v _ hx => hV.preserves v hx⟩

/-! ## One independent tight equation per incident vertex -/

/-- The linear part of a tetrahedron inequality. -/
def slope (x : Pair) : Triple →ₗ[ℝ] ℝ where
  toFun g := cells g x - cells 0 x
  map_add' g h := by
    simp only [cells,Pi.add_apply,Pi.zero_apply]
    split_ifs <;> ring
  map_smul' c g := by
    simp only [cells,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem cells_add (f g : Triple) (x : Pair) :
    cells (f+g) x = cells f x + slope x g := by
  change cells (f+g) x = cells f x + (cells g x - cells 0 x)
  simp only [cells,Pi.add_apply,Pi.zero_apply]
  split_ifs <;> ring

/-- When two cells have zero mass, the two equations have opposite
linear parts after restricting the motion to fractional entries. -/
theorem slopes_opposite {x y : Pair} (hxy : x ≠ y) (hx : cells f x = 0)
    (hy : cells f y = 0) {g : Triple} (hg : ∀ i, ¬Fractional (f i) → g i = 0) :
    slope x g = -slope y g := by
  obtain ⟨i,hi⟩ := (show ∀ x y : Pair, x ≠ y → ∃ i, alt i x = y by decide) x y hxy
  have h := cells_pair f x i
  have h' := cells_pair (f+g) x i
  rw [hi,hx,hy] at h
  rw [hi,cells_add,cells_add,hx,hy,Pi.add_apply] at h'
  have hi' : ¬Fractional (f i) := by
    rintro ⟨hl,hu⟩
    split at h <;> linarith
  rw [hg i hi',add_zero, ← h] at h'
  linarith

/-- On the free coordinates, satisfying all the active equations is
equivalent to satisfying one homogeneous linear equation. -/
theorem one_equation (f : Triple) :
    ∃ L : Triple →ₗ[ℝ] ℝ, ∀ g : Triple, (∀ i, ¬Fractional (f i) → g i = 0) →
      ((∀ x ∈ tight f, cells (f+g) x = 0) ↔ L g = 0) := by
  rcases (tight f).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact ⟨0, fun _ _ => by simp [he]⟩
  have h₀ : cells f x = 0 := (mem_filter.mp hx).2
  refine ⟨slope x, fun g hg => ⟨?_,?_⟩⟩
  · intro h
    simpa only [cells_add,h₀,zero_add] using h x hx
  · intro h y hy
    have h₁ : cells f y = 0 := (mem_filter.mp hy).2
    rw [cells_add,h₁,zero_add]
    by_cases he : y = x
    · exact he.symm ▸ h
    rw [slopes_opposite he h₁ h₀ hg,h,neg_zero]

/-! ## Sign transport on the cycle -/

theorem complement_iff (A : Array3) (v : Face) (hd : degree (line A v) = 2) :
    v ∈ complementations A ↔ ∃ i, line A v i = 1 := by
  have hb := fixedOnes_bound (line A v)
  simp only [complementations,mem_filter,mem_univ,true_and,hd]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (fixedOnes (line A v)).card by omega)
    exact ⟨i,(mem_filter.mp hi).2⟩
  · rintro ⟨i,hi⟩
    have hp := card_pos.mpr (show (fixedOnes (line A v)).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    omega

/-- At each vertex of the cycle, the two incident displacements agree
up to the sign prescribed by the fixed bit. -/
theorem TwoSided.at_degree_two (h : TwoSided A V) (v : Face) (hd : degree (line A v) = 2) :
    ∃ i, Fractional (line A v (i+1)) ∧ Fractional (line A v (i+2)) ∧
      (v ∈ complementations A ↔ line A v i = 1) ∧
      line V v (i+1) =
        if v ∈ complementations A then -line V v (i+2) else line V v (i+2) := by
  have hf := valid_line (show A ∈ polytope by simpa using h 0 (by norm_num)) v
  obtain ⟨i,h₁,h₂,hi⟩ := degree_two hf hd
  have hc : v ∈ complementations A ↔ line A v i = 1 := by
    rw [complement_iff A v hd]
    refine ⟨?_,fun e => ⟨i,e⟩⟩
    rintro ⟨j,hj⟩
    rcases (show ∀ i j : Axis, j = i ∨ j = i+1 ∨ j = i+2 by decide) i j with e|e|e
    · exact e ▸ hj
    · exact False.elim (h₁.2.ne (e ▸ hj))
    · exact False.elim (h₂.2.ne (e ▸ hj))
  refine ⟨i,h₁,h₂,hc,?_⟩
  by_cases hv : v ∈ complementations A
  · rw [if_pos hv]
    exact (h.sign v i).2 (hc.mp hv)
  · rw [if_neg hv]
    exact (h.sign v i).1 (hi.resolve_right fun a => hv (hc.mpr a.1)).1

end FirstBatch.III.Perturb
