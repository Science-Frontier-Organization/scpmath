import FirstBatch.III.Bits
import FirstBatch.III.Rounding
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Log

/-! # The dominating-set parameter, Hamming bounds and the label lemma -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {n m : ℕ}

def Dominates (C : Finset (Word n)) : Prop :=
  ∀ t, ∃ w ∈ C, Near t w

private theorem has_dom (n : ℕ) :
    ∃ k, ∃ C : Finset (Word n), Dominates C ∧ C.card = k :=
  ⟨_, univ, fun t => ⟨t, mem_univ _, Near.refl _⟩, rfl⟩

/-- Domination number of the actual binary cube with the closed one-neighborhood. -/
def gamma (n : ℕ) : ℕ := by
  classical
  exact Nat.find (has_dom n)

theorem minimum_dom (n : ℕ) : ∃ C : Finset (Word n), Dominates C ∧ C.card = gamma n := by
  classical
  exact Nat.find_spec (has_dom n)

theorem gamma_le {C : Finset (Word n)} (h : Dominates C) : gamma n ≤ C.card := by
  classical
  exact Nat.find_min' (has_dom n) ⟨C, h, rfl⟩

theorem gamma_pos (n : ℕ) : 0 < gamma n := by
  obtain ⟨C, hC, hc⟩ := minimum_dom n
  obtain ⟨v, hv, _⟩ := hC 0
  exact hc ▸ card_pos.mpr (show C.Nonempty from ⟨v,hv⟩)

theorem gamma_le_pow (n : ℕ) : gamma n ≤ 2 ^ n := by
  obtain ⟨C, _, hc⟩ := minimum_dom n
  simpa only [hc, card_word] using card_le_univ C

@[simp] theorem gamma_zero : gamma 0 = 1 := by
  have h := gamma_le_pow 0
  have h' := gamma_pos 0
  simp only [pow_zero] at h
  omega

theorem select_centers {C : Finset (Word n)} (h : Dominates C) :
    ∃ k : Word n → Word n, ∀ t, k t ∈ C ∧ Near t (k t) ∧ (k t = t ↔ t ∈ C) := by
  classical
  have hs (t : Word n) : ∃ w, w ∈ C ∧ Near t w ∧ (w = t ↔ t ∈ C) := by
    by_cases ht : t ∈ C
    · exact ⟨t, ht, Near.refl t, by simp [ht]⟩
    obtain ⟨w, hw, hn⟩ := h t
    exact ⟨w, hw, hn, ⟨fun he => he ▸ hw, fun he => (ht he).elim⟩⟩
  exact Classical.axiomOfChoice hs

/-- Copy a covering into both halves of the next dimension. -/
theorem gamma_step (n : ℕ) : gamma (n+1) ≤ 2 * gamma n := by
  obtain ⟨C, hC, hc⟩ := minimum_dom n
  let A := (univ : Finset Bit) ×ˢ C
  let f := fun z : Bit × Word n => prepend z.1 z.2
  have hd : Dominates (A.image f) := by
    intro x
    obtain ⟨y, hy, hn⟩ := hC (rest x)
    refine ⟨prepend (x 0) y, mem_image.mpr ⟨(x 0, y), mem_product.mpr
      ⟨mem_univ _, hy⟩, rfl⟩, ?_⟩
    rw [near_iff]
    have hd := dist_prepend (x 0) (x 0) (rest x) y
    rw [prepend_rest, if_pos rfl, zero_add] at hd
    exact hd.trans_le ((near_iff ..).mp hn)
  refine (gamma_le hd).trans (card_image_le.trans ?_)
  simp [A, hc, ZMod.card, Bit]

/-- Volume bound. The map lists the center followed by all its single-bit flips. -/
theorem gamma_volume (n : ℕ) : 2 ^ n ≤ gamma n * (n+1) := by
  obtain ⟨C, hC, hc⟩ := minimum_dom n
  let f := fun z : C × Option (Fin n) =>
    match z.2 with
    | none => z.1.val
    | some j => flip z.1.val j
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨w, hw, hn⟩ := hC t
    rcases hn.symm with he | ⟨i,hi⟩
    · exact ⟨(⟨w,hw⟩,none), he⟩
    · exact ⟨(⟨w,hw⟩,some i), hi.symm⟩
  simpa [Fintype.card_prod, hc] using Fintype.card_le_of_surjective f hf

/-- Linear extension of the labels of the coordinates. -/
def labels (a : Fin n → Word m) (x : Word n) : Word m := ∑ i, x i • a i

theorem labels_add (a : Fin n → Word m) (x y : Word n) :
    labels a (x+y) = labels a x + labels a y := by
  simp only [labels, Pi.add_apply, add_smul, sum_add_distrib]

@[simp] theorem labels_unit (a : Fin n → Word m) (i : Fin n) : labels a (unit i) = a i := by
  simp [labels, unit, ite_smul]

theorem labels_flip (a : Fin n → Word m) (x : Word n) (i : Fin n) :
    labels a (flip x i) = labels a x + a i := by
  rw [flip, labels_add, labels_unit]

private theorem exists_labels (hm : 2 ^ m ≤ n + 1) :
    ∃ a : Fin n → Word m, ∀ v, v ≠ 0 → ∃ i, a i = v := by
  let V := {v : Word m // v ≠ 0}
  have hv : Fintype.card V ≤ Fintype.card (Fin n) := by
    have h := Fintype.card_subtype_compl (fun v : Word m => v = 0)
    simp only [Fintype.card_subtype_eq, card_word] at h
    rw [Fintype.card_fin]
    exact h.trans_le (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hv
  let a := Function.extend e (fun v : V => v.val) (fun _ => (0 : Word m))
  refine ⟨a, fun v h => ⟨e ⟨v,h⟩, ?_⟩⟩
  exact e.injective.extend_apply _ _ _

/-- A surjective parity-check construction, with its exact kernel size.
It also covers dimensions above a perfect length. -/
theorem hamming_code (hm : 2 ^ m ≤ n + 1) :
    ∃ a : Fin n → Word m, Function.Surjective (labels a) ∧
      Dominates (univ.filter fun t => labels a t = 0) ∧
      (univ.filter fun t => labels a t = 0).card * 2^m = 2^n := by
  obtain ⟨a, ha⟩ := exists_labels hm
  let C := univ.filter (fun t => labels a t = 0)
  have dom : Dominates C := by
    intro t
    by_cases h : labels a t = 0
    · exact ⟨t, mem_filter.mpr ⟨mem_univ _, h⟩, Near.refl _⟩
    obtain ⟨i, hi⟩ := ha (labels a t) h
    exact ⟨flip t i, mem_filter.mpr ⟨mem_univ _, by rw [labels_flip, hi, word_double]⟩,
      Or.inr ⟨i,rfl⟩⟩
  have hs : Function.Surjective (labels a) := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [labels, hv]⟩
    obtain ⟨i, hi⟩ := ha v hv
    exact ⟨unit i, (labels_unit a i).trans hi⟩
  choose rep hr using hs
  let f := fun z : C × Word m => z.1.val + rep z.2
  have hlabel (z : C × Word m) : labels a (f z) = z.2 := by
    rw [show f z = _ from rfl, labels_add, hr, (mem_filter.mp z.1.2).2, zero_add]
  have hinj : Function.Injective f := by
    intro x y he
    have hxy : x.2 = y.2 := by rw [← hlabel x, he, hlabel y]
    exact Prod.ext (Subtype.ext (add_right_cancel (by
      unfold f at he
      rw [hxy] at he
      exact he))) hxy
  have hsurj : Function.Surjective f := by
    intro t
    have ht : t + rep (labels a t) ∈ C := mem_filter.mpr
      ⟨mem_univ _,by rw [labels_add,hr,word_double]⟩
    exact ⟨(⟨_,ht⟩,labels a t),word_twice ..⟩
  have hb := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  refine ⟨a,fun z => ⟨rep z,hr z⟩,dom,?_⟩
  simpa only [Fintype.card_prod, Fintype.card_coe, card_word,C] using hb

theorem gamma_hamming (hm : 2 ^ m ≤ n + 1) : gamma n * 2 ^ m ≤ 2 ^ n := by
  obtain ⟨_,_,hd,hc⟩ := hamming_code hm
  exact (Nat.mul_le_mul_right _ (gamma_le hd)).trans_eq hc

def loss (n : ℕ) : ℝ := 1 - (gamma n : ℝ) / 2 ^ n
def Λ (d : ℕ) : ℝ := loss (d / 2)

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]
  exact_mod_cast gamma_le_pow n

theorem loss_le_one (n : ℕ) : loss n ≤ 1 := sub_le_self _ (by positivity)

@[simp] theorem loss_zero : loss 0 = 0 := by simp [loss]

theorem loss_mono : Monotone loss := by
  apply monotone_nat_of_le_succ
  intro i
  unfold loss
  apply sub_le_sub le_rfl
  rw [pow_succ, ← div_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact_mod_cast gamma_step i

theorem loss_bounds (n : ℕ) :
    1 - 1 / (2:ℝ) ^ Nat.log 2 (n+1) ≤ loss n ∧ loss n ≤ 1 - 1 / ((n:ℝ)+1) := by
  constructor
  · apply sub_le_sub le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast gamma_hamming (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  · apply sub_le_sub le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast gamma_volume n

theorem perfect_loss (h : n+1 = 2 ^ m) : loss n = 1 - 1 / (2:ℝ)^m := by
  have hb := loss_bounds n
  rw [h, Nat.log_pow (by decide : 1 < (2:ℕ))] at hb
  have hc : (n:ℝ)+1 = 2^m := by exact_mod_cast h
  rw [hc] at hb
  exact le_antisymm hb.2 hb.1

theorem loss_pos (hn : 0 < n) : 0 < loss n := by
  have h : loss 1 = 1 - 1 / (2:ℝ)^1 := perfect_loss (by decide)
  exact lt_of_lt_of_le (by rw [h]; norm_num : 0 < loss 1) (loss_mono hn)

theorem lambda_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Λ d := loss_pos (by omega)

private theorem integer_labels (A B : Word n → ℤ)
    (hstep : ∀ t w, Near t w → A w ≤ B t + 1)
    (hgood : ∀ t, ∃ w, Near t w ∧ A w ≤ B t) :
    (∑ t, (A t : ℝ)) - (∑ t, (B t : ℝ)) ≤ (2:ℝ)^n - gamma n := by
  let S := univ.filter fun t => A t ≤ B t
  have hd : Dominates S := by
    intro t
    by_cases ht : A t ≤ B t
    · exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, Near.refl t⟩
    obtain ⟨w, hn, hw⟩ := hgood t
    have h := hstep w t hn.symm
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, by omega⟩, hn⟩
  have hh : (∑ t, ((A t : ℝ) - (B t : ℝ))) ≤
      ∑ t, (1 - (if t ∈ S then 1 else 0) : ℝ) := by
    refine sum_le_sum fun t _ => ?_
    split
    next ht =>
      have h : (A t : ℝ) ≤ B t := by exact_mod_cast (mem_filter.mp ht).2
      linarith
    next =>
      have h : (A t : ℝ) ≤ (B t : ℝ) + 1 := by exact_mod_cast hstep t t (Near.refl _)
      linarith
  rw [sum_sub_distrib, sum_sub_distrib] at hh
  have hm : (gamma n : ℝ) ≤ S.card := by exact_mod_cast gamma_le hd
  simp only [sum_const, card_univ, card_word, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_one, ← sum_filter, filter_mem_eq_inter, univ_inter] at hh
  linarith

/-- Lemma 3, real-label bound. Only the upper half of the local absolute-value
inequality is needed for this direction. -/
theorem slice_bound (A B : Word n → ℝ)
    (hstep : ∀ t w, Near t w → A w ≤ B t + 1)
    (hgood : ∀ t, ∃ w, Near t w ∧ A w ≤ B t) :
    (∑ t, A t) - (∑ t, B t) ≤ (2:ℝ)^n - gamma n := by
  have h (s : ℝ) := integer_labels (fun t => rounded s (A t)) (fun t => rounded s (B t))
    (by
      intro t w hw
      rw [← rounded_one]
      exact rounded_mono s (hstep t w hw))
    (by
      intro t
      obtain ⟨w, hn, h⟩ := hgood t
      exact ⟨w, hn, rounded_mono s h⟩)
  simpa using average_difference A (fun _ => 1) B (fun _ => 1) ((2:ℝ)^n - gamma n)
    (by intro t _ _; simpa using h t)

end FirstBatch.III
