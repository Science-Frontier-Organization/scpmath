import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Binary words and parity coordinates

Bit addition is xor. All changes of coordinates below are made on actual binary
words. In particular `flip` changes one coordinate, even in dimension one. -/

open Finset
namespace FirstBatch.III

abbrev Bit := ZMod 2
abbrev Word (d : ℕ) := Fin d → Bit

variable {d : ℕ}

theorem bit_cases : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

@[simp] theorem bit_double : ∀ b : Bit, b + b = 0 := by decide

@[simp] theorem bit_plus_one : ∀ b : Bit, b + 1 ≠ b := by decide

@[simp] theorem bit_one_plus : ∀ b : Bit, 1 + b ≠ b := by decide

@[simp] theorem bit_twice : ∀ a b : Bit, a + b + b = a := by decide

@[simp] theorem bit_twice' : ∀ a b : Bit, a + (a + b) = b := by decide

theorem bit_ne_iff : ∀ a b : Bit, a ≠ b ↔ b = a + 1 := by decide

theorem bit_eq_zero : ∀ a b : Bit, a + b = 0 ↔ a = b := by decide

theorem bit_sum {R : Type} [AddCommMonoid R] (f : Bit → R) :
    ∑ b, f b = f 0 + f 1 := by
  have e : (univ : Finset Bit) = {0, 1} := by decide
  rw [e]
  simp

@[simp] theorem card_word (d : ℕ) : Fintype.card (Word d) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

@[simp] theorem word_double (x : Word d) : x + x = 0 := by
  funext i
  simp

@[simp] theorem word_twice (x y : Word d) : x + y + y = x := by
  rw [add_assoc, word_double, add_zero]

@[simp] theorem word_twice' (x y : Word d) : x + (x + y) = y := by
  rw [← add_assoc, word_double, zero_add]

def unit (i : Fin d) : Word d := fun j => if j = i then 1 else 0

def flip (x : Word d) (i : Fin d) : Word d := x + unit i

@[simp] theorem flip_self (x : Word d) (i : Fin d) : flip (flip x i) i = x :=
  word_twice x _

theorem flip_apply (x : Word d) (i j : Fin d) :
    flip x i j = x j + if j = i then 1 else 0 := rfl

@[simp] theorem flip_at (x : Word d) (i : Fin d) : flip x i i = x i + 1 := by
  simp [flip_apply]

@[simp] theorem flip_ne (x : Word d) (i : Fin d) : flip x i ≠ x :=
  fun h => bit_plus_one (x i) (by simpa only [flip_at] using congrFun h i)

theorem flip_away (x : Word d) {i j : Fin d} (h : j ≠ i) : flip x i j = x j := by
  simp [flip_apply, h]

theorem flip_unique {x y : Word d} {i : Fin d} (hi : x i ≠ y i)
    (ho : ∀ j, j ≠ i → x j = y j) : y = flip x i := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flip_at]
    exact (bit_ne_iff _ _).mp hi
  · rw [flip_away x h, ho _ h]

def flipEquiv (i : Fin d) : Word d ≃ Word d where
  toFun x := flip x i
  invFun x := flip x i
  left_inv x := flip_self x i
  right_inv x := flip_self x i

def parity (x : Word d) : Bit := ∑ i, x i

@[simp] theorem parity_zero : parity (0 : Word d) = 0 := by simp [parity]

@[simp] theorem parity_unit (i : Fin d) : parity (unit i) = 1 := by
  simp [parity, unit]

theorem parity_add (x y : Word d) : parity (x + y) = parity x + parity y := by
  simp [parity, sum_add_distrib]

@[simp] theorem parity_flip (x : Word d) (i : Fin d) :
    parity (flip x i) = parity x + 1 := by
  rw [flip, parity_add, parity_unit]

theorem sum_units (x : Word d) : ∑ i, x i • unit i = x := by
  funext j
  simp [sum_apply, Pi.smul_apply, unit, smul_eq_mul]

def prepend (b : Bit) (x : Word d) : Word (d+1) := Fin.cons b x
def append (x : Word d) (b : Bit) : Word (d+1) := Fin.snoc x b
def rest (x : Word (d+1)) : Word d := Fin.tail x

@[simp] theorem prepend_zero (b : Bit) (x : Word d) : prepend b x 0 = b := Fin.cons_zero ..

@[simp] theorem prepend_succ (b : Bit) (x : Word d) (i : Fin d) :
    prepend b x i.succ = x i := Fin.cons_succ ..

@[simp] theorem append_cast (x : Word d) (b : Bit) (i : Fin d) :
    append x b i.castSucc = x i := Fin.snoc_castSucc ..

@[simp] theorem append_last (x : Word d) (b : Bit) :
    append x b (Fin.last d) = b := Fin.snoc_last ..

@[simp] theorem rest_prepend (b : Bit) (x : Word d) : rest (prepend b x) = x :=
  Fin.tail_cons ..

@[simp] theorem prepend_rest (x : Word (d+1)) : prepend (x 0) (rest x) = x :=
  Fin.cons_self_tail ..

theorem rest_apply (x : Word (d+1)) (i : Fin d) : rest x i = x i.succ := rfl

@[simp] theorem parity_prepend (b : Bit) (x : Word d) :
    parity (prepend b x) = b + parity x := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem parity_append (b : Bit) (x : Word d) :
    parity (append x b) = parity x + b := by
  unfold parity
  rw [Fin.sum_univ_castSucc]
  simp

theorem prepend_add (a b : Bit) (x y : Word d) :
    prepend a x + prepend b y = prepend (a+b) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp

theorem append_add (a b : Bit) (x y : Word d) :
    append x a + append y b = append (x+y) (a+b) := by
  funext i
  cases i using Fin.lastCases <;> simp

theorem flip_prepend (b : Bit) (x : Word d) (i : Fin d) :
    flip (prepend b x) i.succ = prepend b (flip x i) := by
  funext j
  cases j using Fin.cases <;> simp [flip_apply, Ne.symm (Fin.succ_ne_zero i)]

theorem flip_append (b : Bit) (x : Word d) (i : Fin d) :
    flip (append x b) i.castSucc = append (flip x i) b := by
  funext j
  cases j using Fin.lastCases <;> simp [flip_apply, Ne.symm (Fin.castSucc_ne_last i)]

def extend (b : Bit) (x : Word d) := prepend (b + parity x) x

@[simp] theorem parity_extend (b : Bit) (x : Word d) : parity (extend b x) = b := by
  simp [extend]

@[simp] theorem rest_extend (b : Bit) (x : Word d) : rest (extend b x) = x := by
  simp [extend]

theorem extend_rest {b : Bit} (x : Word (d+1)) (h : parity x = b) :
    extend b (rest x) = x := by
  subst b
  have hp := parity_prepend (x 0) (rest x)
  rw [prepend_rest] at hp
  rw [extend, hp, bit_twice, prepend_rest]

theorem extend_injective (b : Bit) : Function.Injective (@extend d b) :=
  Function.LeftInverse.injective (rest_extend b)

@[simp] theorem flip_extend_zero (b : Bit) (x : Word d) :
    flip (extend b x) 0 = extend (b+1) x := by
  funext i
  cases i using Fin.cases <;> simp [flip_apply, extend, add_right_comm]

@[simp] theorem flip_extend_succ (b : Bit) (x : Word d) (i : Fin d) :
    flip (extend b x) i.succ = extend (b+1) (flip x i) := by
  rw [extend, extend, flip_prepend, parity_flip]
  rw [add_add_add_comm, bit_double, add_zero]

/-- The closed one-neighborhood in the binary cube. -/
def Near (x y : Word d) : Prop := x = y ∨ ∃ i, y = flip x i

theorem Near.refl (x : Word d) : Near x x := Or.inl rfl

theorem Near.symm {x y : Word d} : Near x y → Near y x := by
  rintro (rfl | ⟨i, rfl⟩)
  · exact Near.refl _
  · exact Or.inr ⟨i, (flip_self x i).symm⟩

theorem near_extend {x y : Word d} (b : Bit) :
    Near x y ↔ ∃ i, extend (b+1) y = flip (extend b x) i := by
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, (flip_extend_zero b x).symm⟩
    · exact ⟨i.succ, (flip_extend_succ b x i).symm⟩
  · rintro ⟨i, h⟩
    cases i using Fin.cases with
    | zero =>
      rw [flip_extend_zero] at h
      exact Or.inl ((extend_injective _) h).symm
    | succ i =>
      rw [flip_extend_succ] at h
      exact Or.inr ⟨i, (extend_injective _) h⟩

theorem dist_sum (x y : Word d) :
    hammingDist x y = ∑ i, if x i = y i then 0 else 1 := by
  simp only [hammingDist, card_filter, ne_eq, ite_not]

theorem dist_flip (x : Word d) (i : Fin d) : hammingDist x (flip x i) = 1 := by
  have h : univ.filter (fun j : Fin d => x j ≠ flip x i j) = ({i} : Finset _) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [Ne.symm (bit_plus_one _)]
    · simp [flip_away x hj, hj]
  rw [hammingDist, h, card_singleton]

theorem dist_one_iff (x y : Word d) :
    hammingDist x y = 1 ↔ ∃ i, y = flip x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    have hh : ∀ j, x j ≠ y j ↔ j = i := by
      intro j
      simpa using (show j ∈ univ.filter (fun j => x j ≠ y j) ↔ j ∈ ({i} : Finset _) by rw [hi])
    exact ⟨i, flip_unique ((hh i).mpr rfl) fun j hj => of_not_not (mt (hh j).mp hj)⟩
  · rintro ⟨i, rfl⟩
    exact dist_flip x i

theorem near_iff (x y : Word d) : Near x y ↔ hammingDist x y ≤ 1 := by
  rw [Near, ← dist_one_iff, ← hammingDist_eq_zero]
  omega

/-- Flipping a disagreement removes exactly one unit of distance. -/
theorem dist_flip_drop {x y : Word d} {i : Fin d} (hi : x i ≠ y i) :
    hammingDist x (flip y i) + 1 = hammingDist x y := by
  let s := univ.filter fun j => x j ≠ y j
  have he : univ.filter (fun j => x j ≠ flip y i j) = s.erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      have hu : x i = y i + 1 := (bit_ne_iff _ _).mp hi.symm
      simp [hu]
    · simp [flip_away y hj, hj, s]
  have him : i ∈ s := by simp [s, hi]
  change (univ.filter (fun j => x j ≠ flip y i j)).card + 1 = s.card
  rw [he]
  exact card_erase_add_one him

theorem dist_flip_le (x y : Word d) (i : Fin d) :
    hammingDist x (flip y i) ≤ hammingDist x y + 1 := by
  simpa only [dist_flip] using hammingDist_triangle x y (flip y i)

theorem dist_prepend (a b : Bit) (x y : Word d) :
    hammingDist (prepend a x) (prepend b y) = (if a = b then 0 else 1) + hammingDist x y := by
  rw [dist_sum, Fin.sum_univ_succ, dist_sum]
  simp

theorem dist_append (a b : Bit) (x y : Word d) :
    hammingDist (append x a) (append y b) = hammingDist x y + (if a = b then 0 else 1) := by
  rw [dist_sum, Fin.sum_univ_castSucc, dist_sum]
  simp

theorem dist_extend_same {x y : Word d} (h : Near x y) (b : Bit) :
    hammingDist (extend b x) (extend b y) = if x = y then 0 else 2 := by
  rcases h with rfl | ⟨i, rfl⟩
  · simp
  · rw [extend, extend, dist_prepend, parity_flip, dist_flip]
    simp [Ne.symm (flip_ne x i), Ne.symm (bit_plus_one _)]

theorem dist_extend_diff {x y : Word d} (h : Near x y) (b : Bit) :
    hammingDist (extend b x) (extend (b+1) y) = 1 :=
  (dist_one_iff ..).mpr ((near_extend _).mp h)

end FirstBatch.III
