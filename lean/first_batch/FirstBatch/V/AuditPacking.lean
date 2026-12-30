import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import FirstBatch.V.IID

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

/-! The finite renewal computations of Appendix B use nonnegative integer
coefficients. Store a row of the recurrence in one natural number, certify
all its prefixes, and use the size bound only at extraction. -/

def base : ℕ := 2^248
theorem base_pos : 0 < base := by unfold base; positivity

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * base^n

def Copies (x : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ j ≤ n, x ≡ pack f j [MOD base^j]

def digit (x j : ℕ) := x / base^j % base

def rep : ℕ → ℕ
  | 0 => 0
  | c+1 => 1 + base * rep c

def shift (z c : ℕ) (f : ℕ → ℕ) (b : ℕ) := if c ≤ b then f (b-c) else z
def pad (z c x : ℕ) := x * base^c + z * rep c

variable {x y n : ℕ} {f g : ℕ → ℕ}

theorem pack_lt (h : ∀ j, f j < base) (i : ℕ) : pack f i < base^i := by
  have := base_pos
  induction i with
  | zero => simp [pack]
  | succ i ih =>
    calc
      _ < base^i + f i * base^i := by rw [pack]; exact Nat.add_lt_add_right ih _
      _ = (f i+1)*base^i := by ring
      _ ≤ base*base^i := Nat.mul_le_mul_right _ (h i)
      _ = _ := (pow_succ' base i).symm

theorem Copies.digit_eq (p : Copies x f n) (h : ∀ j, f j < base) {i : ℕ} (hi : i < n) :
    digit x i = f i := by
  have b := base_pos
  have e : x % base^(i+1) = pack f (i+1) := Eq.trans (p _ hi) (Nat.mod_eq_of_lt (pack_lt h _))
  rw [digit,←Nat.mod_mul_right_div_self,←pow_succ,e,pack,Nat.add_mul_div_right _ _
    (by positivity : 0 < base^i),Nat.div_eq_of_lt (pack_lt h _),zero_add]

theorem Copies.zero (x : ℕ) (f : ℕ → ℕ) : Copies x f 0 := by
  rintro j hj
  rw [Nat.eq_zero_of_le_zero hj]
  simp [Nat.ModEq,Nat.mod_one]

theorem Copies.shorter (p : Copies x f n) {j : ℕ} (e : j ≤ n) : Copies x f j :=
  fun k h => p k (h.trans e)

theorem Copies.add (p : Copies x f n) (q : Copies y g n) :
    Copies (x+y) (fun j => f j + g j) n := by
  intro j hj
  have e : pack (fun j => f j + g j) j = pack f j + pack g j := by
    clear hj
    induction j with
    | zero => simp [pack]
    | succ j ih => rw [pack,ih,pack,pack]; ring
  rw [e]
  exact (p _ hj).add (q _ hj)

theorem Copies.mul (p : Copies x f n) (k : ℕ) :
    Copies (x*k) (fun j => f j * k) n := by
  intro j hj
  have e : pack (fun j => f j * k) j = pack f j * k := by
    clear hj
    induction j with
    | zero => simp [pack]
    | succ j ih => rw [pack,ih,pack]; ring
  rw [e]
  exact (p _ hj).mul_right k

theorem pad_step (z c x : ℕ) : pad z (c+1) x = z + base * pad z c x := by
  rw [pad,pad,rep,pow_succ]
  ring

theorem pack_step (z c : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    pack (shift z (c+1) f) (j+1) = z + base * pack (shift z c f) j := by
  induction j with
  | zero => simp [pack,shift]
  | succ j ih =>
    rw [pack,ih,pack,pow_succ,
      show shift z (c+1) f (j+1) = shift z c f j by simp [shift]]
    ring

theorem Copies.pad_by (p : Copies x f n) (z c : ℕ) :
    Copies (pad z c x) (shift z c f) (n+c) := by
  induction c with
  | zero => simpa [pad,rep,show shift z 0 f = f by ext; simp [shift]] using p
  | succ c ih =>
    rintro (_|j) hj
    · simp [Nat.ModEq,Nat.mod_one]
    rw [pad_step,pack_step,pow_succ']
    exact ((ih j (by omega)).mul_left' base).add_left z

theorem Copies.next (p : Copies x f n) (z : ℕ) {c : ℕ} (h : 0 < c) :
    Copies (pad z c x) (shift z c f) (n+1) :=
  (p.pad_by z c).shorter (by omega)

end Audit

end
end FirstBatch.V
