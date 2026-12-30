import FirstBatch.IV.HistoryTable
import FirstBatch.IV.PointerBridge
import Mathlib.Tactic.LinearCombination

namespace FirstBatch.IV.Checks
open Finset

/-! The actual process restricted to n rows is uniform on the
finite histories. Thus all raw numbers in the audit are unnormalised
moments of the original laws. -/

open MeasureTheory
open scoped Classical
noncomputable section

variable {b n j : ℕ}

def sample (U : Book b n) : Sample b := fun s => extend U s.1 s.2
def readBook (n : ℕ) (ω : Sample b) : Book b n := fun i j => ω (i.val,j)

lemma read_iff (ω : Sample b) (U : Book b n) :
    ω ∈ Slot.cylinder n (sample U) ↔ readBook n ω = U := by
  constructor
  · intro h
    ext i k
    have e := h (i.val,k) ((mem_slots ..).mpr i.isLt)
    rw [sample,extend,dif_pos i.isLt] at e
    exact congrArg Fin.val e
  · intro h
    rintro ⟨i,k⟩ hs
    have hi := (mem_slots ..).mp hs
    rw [sample,extend,dif_pos hi]
    exact congrFun (congrFun h ⟨i,hi⟩) k

/-- Finite cylinder expansion before cancelling the common mass. -/
lemma book_weighted (n : ℕ) (f : Book b n → ℝ) :
    (∫ ω, f (readBook n ω) ∂pointerLaw b) =
    (∏ s ∈ slots b n, 1/(s.1+1:ℝ)) * ∑ U, f U := by
  let t (U : Book b n) := Slot.cylinder n (sample U)
  let g (U : Book b n) (ω : Sample b) := (t U).indicator (fun _ => f U) ω
  have he : (fun ω => f (readBook n ω)) = fun ω => ∑ U, g U ω := by
    funext ω
    simp [g,t,Set.indicator,read_iff]
  have hm (U : Book b n) : MeasurableSet (t U) := Slot.measurable_cylinder _ _
  have hi (U : Book b n) : Integrable (g U) (pointerLaw b) :=
    (integrable_const _).indicator (hm U)
  rw [he,integral_finset_sum _ (fun U _ => hi U),mul_sum]
  apply sum_congr rfl
  intro U _
  unfold g
  rw [integral_indicator (hm _),setIntegral_const,smul_eq_mul]
  exact congrArg (· * f U) (Slot.measure_cylinder n (sample U))

lemma sum_books (n : ℕ) (f : Book b n → ℝ) :
    (∑ U, f U) =
      (n.factorial:ℝ)^b * ∫ ω, f (readBook n ω) ∂pointerLaw b := by
  have h := book_weighted n (b:=b) (fun _ => 1)
  rw [integral_const,show (pointerLaw b).real Set.univ = 1 by simp,one_smul,sum_const,card_univ,numBooks,nsmul_eq_mul,
    Nat.cast_pow,mul_one] at h
  rw [book_weighted,←mul_assoc,mul_comm ((n.factorial:ℝ)^b),←h,one_mul]

lemma sample_agree (ω : Sample b) (hj : j ≤ n) :
    adder (extend (readBook n ω)) j = adder (history ω) j := by
  apply adder_congr_prefix (x:=sample (readBook n ω)) _ hj
  intro s hs
  exact ((read_iff ω (readBook n ω)).mpr rfl s hs).symm

def meanX (b n : ℕ) := ∫ ω, (adder (history ω) n : ℝ) ∂pointerLaw b

theorem mean_book (b : ℕ) (hj : j ≤ n) :
    (∑ U : Book b n, (adder (extend U) j:ℝ)) = (n.factorial:ℝ)^b * meanX b j := by
  rw [sum_books]
  simp_rw [sample_agree _ hj]
  rfl

theorem raw_moment (b n k : ℕ) :
    ∫ ω, (adder (history ω) n:ℝ)^k ∂pointerLaw b =
      (moment b n k : ℝ) / (n.factorial:ℝ)^b := by
  have h := sum_books (b:=b) n (fun U => (adder (extend U) n:ℝ)^k)
  simp_rw [sample_agree _ le_rfl] at h
  rw [eq_div_iff (by positivity),mul_comm,←h,moment]
  simp [output]

theorem mean_zero (b : ℕ) : meanX b 0 = 1 := by simp [meanX]

/-- Sum over all rows, with the uniform denominator already cleared. -/
lemma all_rows (b n : ℕ) (v : Fin (n+1) → ℝ) :
    ((n:ℝ)+1) * (∑ p : Fin b → Fin (n+1), ∑ j, v (p j)) =
      b * ((n:ℝ)+1)^b * ∑ i, v i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Fin (n+1))),Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ (n:=b),Fin.consEquiv,Equiv.coe_fn_mk,
      Fin.cons_zero,Fin.cons_succ,sum_add_distrib,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,←mul_sum]
    rw [show ((n:ℝ)+1) * (∑ p : Fin b → Fin (n+1), ∑ j, v (p j)) = _ from ih,pow_succ]
    ring

lemma rows_step (b n : ℕ) (U : Book b n) :
    ((n:ℝ)+1) * (∑ p : Fin b → Fin (n+1),
      (output (snocRow b n (p,U)):ℝ)) =
    ((n:ℝ)+1)^b * (((n:ℝ)+1) * adder (extend U) n +
      b * ∑ j : Fin (n+1), (adder (extend U) j:ℝ)) := by
  have e (p : Fin b → Fin (n+1)) :
      (output (snocRow b n (p,U)):ℝ) =
      (adder (extend U) n:ℝ) + ∑ k, (adder (extend U) (p k):ℝ) := by
    rw [output,adder_succ,finalRow,preserves_values U p le_rfl,Nat.cast_add,Nat.cast_sum]
    exact congrArg _ (sum_congr rfl fun j _ => congrArg (Nat.cast (R:=ℝ))
      (preserves_values U p (Nat.le_of_lt_succ (p j).isLt)))
  simp_rw [e]
  rw [sum_add_distrib,mul_add,all_rows b n (fun j => (adder (extend U) j:ℝ))]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one]
  ring

theorem mean_recurrence (b n : ℕ) :
    ((n:ℝ)+1) * (meanX b (n+1) - meanX b n) = b * ∑ i ∈ range (n+1), meanX b i := by
  have h := sum_congr (rfl : (univ : Finset (Book b n)) = univ) (fun U _ => rows_step b n U)
  rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_sum,mean_book _ le_rfl,←mul_sum,
    sum_comm (f:=fun U j => (adder (extend U) (j : Fin (n+1)):ℝ))] at h
  have e : (∑ U : Book b n, ∑ p : Fin b → Fin (n+1), (output (snocRow b n (p,U)):ℝ)) =
      ((Nat.factorial (n+1)):ℝ)^b * meanX b (n+1) := by
    rw [sum_comm,←Fintype.sum_prod_type (fun z => (output (snocRow b n z):ℝ)),
      Equiv.sum_comp (snocRow b n) (fun U => (output U:ℝ))]
    exact mean_book b le_rfl
  rw [e,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow,
    sum_congr rfl (fun j _ => mean_book b (Nat.le_of_lt_succ (j : Fin (n+1)).isLt)),
    ←mul_sum,←Finset.sum_range (f:=meanX b)] at h
  apply mul_left_cancel₀ (by positivity : ((n:ℝ)+1)^b * (n.factorial:ℝ)^b ≠ 0)
  linear_combination h

#print axioms mean_recurrence
end
end FirstBatch.IV.Checks
