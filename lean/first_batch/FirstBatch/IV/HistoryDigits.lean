import FirstBatch.IV.HistoryBook

namespace FirstBatch.IV.Checks
open Finset

/-! Radix 8192 exceeds the largest number of histories in Table B.1.
Consequently each digit is an exact frequency, with no inter-digit carries.
All numerical checks below are ordinary Lean kernel reductions. -/

def digit (c i : ℕ) := c / 8192^i % 8192

def sumAt (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumAt x k + x k

lemma sumAt_eq (x : ℕ → ℕ) (k : ℕ) : sumAt x k = ∑ i ∈ range k, x i := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih => rw [sumAt,ih,sum_range_succ]

def code (f : ℕ → ℕ) (k : ℕ) := sumAt (fun i => f i * 8192^i) k

theorem code_lt (f : ℕ → ℕ) (h : ∀ i, f i < 8192) (k : ℕ) : code f k < 8192^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    calc
      _ = code f k + f k * 8192^k := rfl
      _ < 8192^k + f k * 8192^k := Nat.add_lt_add_right ih _
      _ = (f k + 1) * 8192^k := by ring
      _ ≤ 8192 * 8192^k := Nat.mul_le_mul_right _ (h k)
      _ = 8192^(k+1) := (pow_succ' ..).symm

theorem code_digit (f : ℕ → ℕ) (h : ∀ i, f i < 8192) {k i : ℕ} (hi : i < k) :
    digit (code f k) i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    change digit (code f k + f k * 8192^k) i = _
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h'
    · rw [digit,Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (code_lt f h i),zero_add,Nat.mod_eq_of_lt (h _)]
    · obtain ⟨v,e⟩ := Nat.pow_dvd_pow 8192 (show i+1 ≤ k from h')
      rw [digit,←Nat.mod_mul_right_div_self,←pow_succ,e,
        show f k * (8192^(i+1)*v) = 8192^(i+1)*(f k*v) by ring,
        Nat.add_mul_mod_self_left,pow_succ,Nat.mod_mul_right_div_self]
      exact ih h'

variable {b n : ℕ}

def topVal (b n : ℕ) := (1+b)^n + 1

noncomputable section

def multiplicity (b n i : ℕ) :=
  (univ.filter (fun U : Book b n => output U = i)).card

theorem multiplicity_le (b n i : ℕ) : multiplicity b n i ≤ n.factorial^b := by
  unfold multiplicity
  rw [←numBooks]
  exact card_le_univ _

theorem book_range (U : Book b n) : output U ∈ range (topVal b n) :=
  mem_range.mpr (Nat.lt_succ_of_le (adder_upper (extend U) _))

theorem group (f : ℕ → ℕ) :
    (∑ i ∈ range (topVal b n), multiplicity b n i * f i) =
      ∑ U : Book b n, f (output U) := by
  have h := sum_fiberwise_of_maps_to (s:=univ) (g:=@output b n) (t:=range (topVal b n))
    (fun U _ => book_range U) (fun U => f (output U))
  rw [←h]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g:=fun _ => f i) (fun U hU => congrArg f (mem_filter.mp hU).2)]
  simp [multiplicity]

theorem packed_code (b n : ℕ) : packed b n = code (multiplicity b n) (topVal b n) := by
  rw [total_packed,code,sumAt_eq,group (fun i => 8192^i)]

theorem exact_digit (h : n.factorial^b < 8192) {i} (hi : i < topVal b n) :
    digit (packed b n) i = multiplicity b n i := by
  rw [packed_code]
  exact code_digit _ (fun j => (multiplicity_le _ _ j).trans_lt h) hi

def distinct (b n : ℕ) := (univ.image (@output b n)).card

def moment (b n r : ℕ) := ∑ U : Book b n, (output U)^r

theorem exact_distinct (h : n.factorial^b < 8192) :
    sumAt (fun i => if 0 < digit (packed b n) i then 1 else 0) (topVal b n)
      = distinct b n := by
  rw [sumAt_eq,sum_boole,Nat.cast_id,distinct]
  congr 1
  ext i
  rw [mem_filter,mem_image,mem_range]
  by_cases hi : i < topVal b n
  · rw [exact_digit h hi,multiplicity,card_pos]
    simp [Finset.Nonempty,hi]
  · exact iff_of_false (fun v => hi v.1) (by
      rintro ⟨U,_,rfl⟩
      exact hi (mem_range.mp (book_range U)))

theorem exact_moment (h : n.factorial^b < 8192) (r : ℕ) :
    sumAt (fun i => digit (packed b n) i * i^r) (topVal b n) = moment b n r := by
  rw [sumAt_eq,moment,←group (fun i => i^r)]
  exact sum_congr rfl fun i hi => congrArg (· * i^r) (exact_digit h (mem_range.mp hi))

end
end FirstBatch.IV.Checks
