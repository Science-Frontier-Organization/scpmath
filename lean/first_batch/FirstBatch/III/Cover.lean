import FirstBatch.III.Cube
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! # Radius-one covering by grouped binary coordinates

For the asymptotic statement in section 4.4 we prove the needed covering
bound, without a prime number theorem. Index groups by projective points of
a finite field. A single changed bit in a chosen group can produce any
new symbol. Part of that symbol maps onto the field and the remaining bits
are a separate parity sum. Every color can thus be reached in one step.

The alphabet-lifting idea is related to the constructions in G. D. Cohen
et al., *Covering Radius 1985–1994*, §3, propositions 3.1, 3.2 and 3.4. -/

noncomputable section
open Finset
open scoped LinearAlgebra.Projectivization
namespace FirstBatch.III.Cover

variable {n m s l : ℕ} {P K T : Type} [Field K]

/-- Every color class dominates. Counting all classes avoids any assumption
that the symbols or the colors occur with equal frequency. -/
theorem of_coloring [Fintype T] (f : Word n → T)
    (hf : ∀ x t, ∃ y, Near x y ∧ f y = t) :
    gamma n * Fintype.card T ≤ 2^n := by
  classical
  let C := fun t => univ.filter fun x => f x = t
  have hc (t : T) : Dominates (C t) := by
    intro x
    obtain ⟨y,hy,he⟩ := hf x t
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩,hy⟩
  calc
    _ = ∑ _ : T, gamma n := by simp [mul_comm]
    _ ≤ ∑ t : T, (C t).card := sum_le_sum fun t _ => gamma_le (hc t)
    _ = _ := by
      simp only [C,card_filter]
      rw [sum_comm]
      simp

abbrev Symbol (s m : ℕ) := Word s × Word m

def syndrome (e : P × Symbol s m ↪ Fin n) (x : Word n) (p : P) : Symbol s m :=
  ∑ a : Symbol s m, x (e (p,a)) • a

theorem syndrome_flip [DecidableEq P] (e : P × Symbol s m ↪ Fin n) (x : Word n)
    (p : P) (a : Symbol s m) (q : P) :
    syndrome e (flip x (e (p,a))) q = syndrome e x q + if q = p then a else 0 := by
  simp only [syndrome,flip_apply,add_smul,sum_add_distrib,e.injective.eq_iff,
    Prod.mk.injEq,ite_smul,one_smul,zero_smul]
  by_cases h : q = p <;> simp [h]

def color [Fintype P] [AddCommGroup T] (e : P × Symbol s m ↪ Fin n)
    (g : P → Symbol s m → T) (x : Word n) :=
  ∑ p, g p (syndrome e x p)

theorem color_flip [Fintype P] [AddCommGroup T] (e : P × Symbol s m ↪ Fin n)
    (g : P → Symbol s m → T) (x : Word n) (p : P) (new : Symbol s m) :
    color e g (flip x (e (p,new - syndrome e x p))) =
      color e g x + (g p new - g p (syndrome e x p)) := by
  classical
  have h (q) : g q (syndrome e (flip x (e (p,new - syndrome e x p))) q) =
      g q (syndrome e x q) + if q = p then g p new - g p (syndrome e x p) else 0 := by
    rw [syndrome_flip]
    by_cases h : q = p <;> simp [h]
  simp [color,h,sum_add_distrib]

private theorem direction (hl : 0 < l) (x : Fin l → K) :
    ∃ p : ℙ K (Fin l → K), ∃ a : K, a • p.rep = x := by
  by_cases hx : x = 0
  · have h1 : (1 : Fin l → K) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hl⟩)
    exact ⟨Projectivization.mk K 1 h1,0,by rw [zero_smul,hx]⟩
  · let p := Projectivization.mk K x hx
    refine ⟨p,?_⟩
    exact (Projectivization.mk_eq_mk_iff' K x p.rep hx p.rep_nonzero).mp p.mk_rep.symm

/-- The two components can be changed simultaneously, within one group.
The zero field direction is allowed if only the binary part must change. -/
theorem reach [Fintype K] [Fintype (ℙ K (Fin l → K))] (hl : 0 < l)
    (e : ℙ K (Fin l → K) × Symbol s m ↪ Fin n)
    (f : Word m → K) (hf : Function.Surjective f) :
    gamma n * Fintype.card (Word s × (Fin l → K)) ≤ 2^n := by
  let g := fun (p : ℙ K (Fin l → K)) (a : Symbol s m) => (a.1, f a.2 • p.rep)
  apply of_coloring (color e g)
  intro x t
  let z := t - color e g x
  obtain ⟨p,a,ha⟩ := direction hl z.2
  let old := syndrome e x p
  obtain ⟨v,hv⟩ := hf (a + f old.2)
  let new : Symbol s m := (z.1 + old.1,v)
  have h : g p new - g p old = z := by
    apply Prod.ext
    · exact add_sub_cancel_right ..
    · change f v • p.rep - f old.2 • p.rep = z.2
      rw [hv,add_smul,add_sub_cancel_right,ha]
  refine ⟨_,Or.inr ⟨e (p,new-old),rfl⟩,?_⟩
  unfold old
  rw [color_flip]
  exact (congrArg (color e g x + ·) h).trans (add_sub_cancel ..)

/-- Quantitative finite bound. The condition reserves enough disjoint groups
of size 2^(s+m) and permits unused coordinates. -/
theorem grouped (K : Type) [Field K] [Fintype K] (hl : 0 < l)
    (hm : Fintype.card K ≤ 2^m)
    (hn : (2^s * 2^m) * Fintype.card K ^ l ≤ n * (Fintype.card K - 1)) :
    gamma n * (2^s * Fintype.card K ^ l) ≤ 2^n := by
  classical
  letI : Fintype (ℙ K (Fin l → K)) := Fintype.ofFinite _
  have h₀ : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hc := Projectivization.card' K (Fin l → K)
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at hc
  have he : Fintype.card (ℙ K (Fin l → K) × Symbol s m) ≤ Fintype.card (Fin n) := by
    simp only [Symbol,Fintype.card_prod,card_word,Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ h₀
    rw [mul_comm _ (2^s*2^m),mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt (show _ < Fintype.card K ^ l by
      rw [hc]; exact Nat.lt_succ_self _))).trans hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card (Word m) by rw [card_word]; exact hm)
  have hs := Function.leftInverse_invFun j.injective
  simpa only [Fintype.card_prod,card_word,Fintype.card_fun,Fintype.card_fin]
    using reach hl e _ hs.surjective

end FirstBatch.III.Cover
