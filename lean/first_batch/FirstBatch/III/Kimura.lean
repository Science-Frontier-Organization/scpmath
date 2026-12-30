import FirstBatch.III.LocalSupport
import Mathlib.Tactic.LinearCombination

/-! # Mixtures of even three-by-three binary matrices

A face is a row or a column. It carries four nonnegative masses. We use a
support-decreasing decomposition, so no polytope integrality or external
facet description is assumed. -/

noncomputable section
open Finset
namespace FirstBatch.III.Local

abbrev Face := Axis ⊕ Axis
abbrev Pattern := Pair × Pair
abbrev Margins := Face → Pair → ℝ

def row (z : Pattern) (i : Axis) : Pair :=
  if i = 0 then z.1 else if i = 1 then z.2 else z.1 + z.2

def col (z : Pattern) (j : Axis) : Pair := (read j z.1, read j z.2)

def showAt (z : Pattern) : Face → Pair := Sum.elim (row z) (col z)

theorem transpose (z : Pattern) (i j : Axis) :
    read j (row z i) = read i (col z j) := by
  unfold row read col
  by_cases h : i = 0
  · simp [h,read]
  by_cases h' : i = 1
  · simp [h', read]
  · simp only [if_neg h, if_neg h']
    exact read_add j _ _

def coherent (M : Margins) : Prop :=
  (∀ f, ∑ x, M f x = ∑ x, M (.inl 0) x) ∧
  ∀ i j u v, read j u = read i v →
    M (.inl i) u + M (.inl i) (alt j u) = M (.inr j) v + M (.inr j) (alt i v)

def nonneg (M : Margins) : Prop := ∀ f x, 0 ≤ M f x

def atom (z : Pattern) : Margins := fun f x => if showAt z f = x then 1 else 0

@[simp] theorem atom_total (z : Pattern) (f : Face) : ∑ x, atom z f x = 1 := by simp [atom]

private theorem atom_pair (z : Pattern) (f : Face) (x : Pair) (i : Axis) :
    atom z f x + atom z f (alt i x) = if read i (showAt z f) = read i x then 1 else 0 := by
  unfold atom
  simp only [same_read]
  by_cases hx : showAt z f = x
  · simp [hx,Ne.symm (alt_ne i x)]
  · simp [hx]

theorem atom_coherent (z : Pattern) : coherent (atom z) := by
  refine ⟨by simp, fun i j u v hu => ?_⟩
  rw [atom_pair, atom_pair]
  simp only [showAt, Sum.elim_inl, Sum.elim_inr, transpose, hu]

def peel (M : Margins) (z : Pattern) (t : ℝ) : Margins := fun f x => M f x - t * atom z f x

theorem peel_coherent {M : Margins} (hM : coherent M) (z : Pattern) (t : ℝ) :
    coherent (peel M z t) := by
  constructor
  · intro f
    simp only [peel, sum_sub_distrib, ← mul_sum, atom_total, hM.1 f]
  · intro i j u v h
    unfold peel
    linear_combination hM.2 i j u v h - t * (atom_coherent z).2 i j u v h

private def D (M : Margins) (a b : Pair) (j : Axis) := M (.inr j) (col (a,b) j)

private theorem count_pair (g : Pair → ℝ) (x : Pair) :
    ∑ i, (g x + g (alt i x)) = 2 * g x + ∑ y, g y := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith [pair_total g x]

private theorem incidence {M : Margins} (hc : coherent M) (a b : Pair) :
    (∑ j, D M a b j) = M (.inl 0) a + M (.inl 1) b + M (.inl 2) (a+b) := by
  let z : Pattern := (a,b)
  let K := ∑ v, M (.inl 0) v
  let q := fun i j : Axis => M (.inl i) (row z i) + M (.inl i) (alt j (row z i))
  have hc₁ (j) : (∑ i, q i j) = 2 * D M a b j + K := by
    simp only [q,hc.2 _ _ _ _ (transpose z _ _)]
    rw [count_pair, hc.1 (.inr j)]
    rfl
  have hr (i) : (∑ j, q i j) = 2 * M (.inl i) (row z i) + K := by
    unfold q
    rw [count_pair,hc.1 (.inl i)]
  have he : (∑ j, (2 * D M a b j + K)) = (∑ i, (2 * M (.inl i) (row z i) + K)) := by
    simp only [← hc₁, ← hr]
    rw [sum_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at he
  have he' : ∑ j, D M a b j = ∑ i, M (.inl i) (row z i) := by linarith
  rw [he', Fin.sum_univ_three]
  rfl

private theorem edge_data {M : Margins} (hc : coherent M) (hn : nonneg M)
    {a : Pair} (ha : 0 < M (.inl 0) a) :
    EdgeData (M (.inl 1)) (fun b => M (.inl 2) (a+b)) (D M a) := by
  have hm (b j i) := hc.2 i j _ _ (transpose (a,b) i j)
  constructor
  · exact fun x => ⟨hn _ _,hn _ _⟩
  · intro x
    rw [incidence hc]
    linarith
  · intro x j
    exact (le_add_of_nonneg_right (hn _ _)).trans_eq (hm x j 1).symm
  · intro x j
    rw [add_alt]
    exact (le_add_of_nonneg_right (hn _ _)).trans_eq (hm x j 2).symm
  · intro x j
    simp [D,col,read_alt]
  · intro x i j hji
    have he : col (a,alt j x) i = alt 0 (col (a,x) i) := by
      change (read i a, read i (alt j x)) = _
      rw [read_other i j x hji.symm]
      simp only [col, alt, ↓reduceIte, Prod.mk_add_mk, add_zero]
    unfold D
    rw [he, ← hm x i 0]
    exact add_pos_of_pos_of_nonneg ha (hn _ _)

private theorem has_supported {M : Margins} (hc : coherent M) (hn : nonneg M)
    (hp : ∃ f x, 0 < M f x) : ∃ z, ∀ f, 0 < M f (showAt z f) := by
  obtain ⟨f,x,hx⟩ := hp
  have ht : 0 < ∑ v, M (.inl 0) v := by
    rw [← hc.1 f]
    exact sum_pos' (fun _ _ => hn _ _) ⟨x,mem_univ _,hx⟩
  have hh : ∃ a, 0 < M (.inl 0) a := by
    by_contra! h
    exact (not_le_of_gt ht) (sum_nonpos fun v _ => h v)
  obtain ⟨a,ha⟩ := hh
  obtain ⟨b,hb,hb',hc'⟩ := (edge_data hc hn ha).supported
  refine ⟨(a,b), ?_⟩
  rintro (i|j)
  · change 0 < M (.inl i) (row (a,b) i)
    rcases (show ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hb'
  · exact hc' j

private def live (M : Margins) : Finset (Face × Pair) :=
  univ.filter fun a => 0 < M a.1 a.2

private theorem decomposition (M : Margins) (hc : coherent M) (hn : nonneg M) :
    ∃ w : Pattern → ℝ, (∀ z, 0 ≤ w z) ∧
      ∀ f x, (∑ z, w z * atom z f x) = M f x := by
  classical
  generalize hsize : (live M).card = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hp : ∃ f x, 0 < M f x
    case neg =>
      push_neg at hp
      exact ⟨fun _ => 0,fun _ => le_rfl, fun f x => by simp [le_antisymm (hp f x) (hn f x)]⟩
    obtain ⟨z,hz⟩ := has_supported hc hn hp
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun f => M f (showAt z f)) univ_nonempty
    let t := M i (showAt z i)
    have ht : 0 < t := hz i
    let N := peel M z t
    have hn' : nonneg N := by
      intro f x
      unfold N peel atom
      split
      next he => rw [mul_one, ← he]; exact sub_nonneg.mpr (hi f (mem_univ _))
      next => rw [mul_zero,sub_zero]; exact hn f x
    have hsub : live N ⊂ live M := by
      constructor
      · intro b hb
        have hv := (mem_filter.mp hb).2
        refine mem_filter.mpr ⟨mem_univ _, hv.trans_le ?_⟩
        exact sub_le_self _ (mul_nonneg ht.le (by unfold atom; split <;> norm_num))
      · intro h
        have hi' : (i,showAt z i) ∈ live M := mem_filter.mpr ⟨mem_univ _,ht⟩
        have hbad := (mem_filter.mp (h hi')).2
        simp [N,peel,atom,t] at hbad
    have hk := (card_lt_card hsub).trans_eq hsize
    obtain ⟨w,hw,he⟩ := ih _ hk N (peel_coherent hc z t) hn' rfl
    refine ⟨fun u => w u + if u = z then t else 0, fun u => add_nonneg (hw u)
      (by split <;> first | exact ht.le | exact le_rfl), ?_⟩
    intro f x
    simp only [add_mul, sum_add_distrib, he, N, peel, ite_mul, zero_mul]
    simp

/-- The normalized mixture theorem for the three-column Kimura polytope. -/
theorem mixture (M : Margins) (hc : coherent M) (hn : nonneg M)
    (ht : ∑ x, M (.inl 0) x = 1) :
    ∃ w : Law Pattern, ∀ f x, w.map (fun z => showAt z f) x = M f x := by
  obtain ⟨w,hw,he⟩ := decomposition M hc hn
  have hs : ∑ z, w z = 1 := by
    simp_rw [← he] at ht
    rw [sum_comm] at ht
    simpa only [← mul_sum, atom_total, mul_one] using ht
  refine ⟨Law.ofFun w hw hs, ?_⟩
  intro f x
  rw [Law.map_apply]
  change (∑ z, if showAt z f = x then w z else 0) = _
  simpa [atom] using he f x

end FirstBatch.III.Local
