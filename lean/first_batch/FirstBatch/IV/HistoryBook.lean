import FirstBatch.IV.Adder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace FirstBatch.IV.Checks
open Finset

/-! Appendix B.1. An exact fold over finite pointer histories.

All sums carry multiplicities. The fold stores the previous values in reverse
order, enumerates all choices with replacement and invokes its continuation
with the accumulated total. Its input histories are the actual dependent
rows of the adder, via a zero extension which is immaterial on a prefix. -/

def addAll (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f x + addAll f xs

def picks (xs : List Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => f r
  | b+1, r => addAll (fun x => picks xs f b (r+x)) xs

def tally (b : Nat) (f : Nat → Nat) : Nat → List Nat → Nat
  | 0, xs => f (xs.headD 0)
  | n+1, xs => picks xs (fun y => tally b f n (y::xs)) b (xs.headD 0)

def packed (b n : Nat) := tally b (fun j => 8192^j) n [1]

abbrev Book (b n : ℕ) := (i : Fin n) → Fin b → Fin (i.val + 1)

variable {b n m : ℕ}

def extend (U : Book b n) : History b :=
  fun i => if h : i < n then U ⟨i,h⟩ else fun _ => 0

def snocRow (b n : ℕ) : ((Fin b → Fin (n+1)) × Book b n) ≃ Book b (n+1) :=
  Fin.snocEquiv (fun i : Fin (n+1) => Fin b → Fin (i.val + 1))

theorem numBooks (b n : ℕ) : Fintype.card (Book b n) = n.factorial^b := by
  induction n with
  | zero => simp [Book]
  | succ n ih =>
    rw [←Fintype.card_congr (snocRow b n),Fintype.card_prod,ih,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.factorial_succ,mul_pow]

theorem preserve (U : Book b n) (p : Fin b → Fin (n+1)) {i : ℕ} (hi : i < n) :
    extend (snocRow b n (p,U)) i = extend U i := by
  rw [extend,dif_pos (hi.trans (Nat.lt_succ_self _)),extend,dif_pos hi]
  exact Fin.snoc_castSucc (α:=fun k : Fin (n+1) => Fin b → Fin (k.val+1)) p U ⟨i,hi⟩

theorem finalRow (U : Book b n) (p : Fin b → Fin (n+1)) :
    extend (snocRow b n (p,U)) n = p := by
  rw [extend,dif_pos (Nat.lt_succ_self _)]
  exact Fin.snoc_last (α:=fun k : Fin (n+1) => Fin b → Fin (k.val+1)) p U

noncomputable section

def snap (U : History b) : ℕ → List ℕ
  | 0 => [1]
  | m+1 => adder U (m+1) :: snap U m

lemma head_snap (U : History b) (m : ℕ) : (snap U m).headD 0 = adder U m := by
  cases m <;> simp [snap]

lemma snap_sum (U : History b) (m : ℕ) (f : ℕ → ℕ) :
    addAll f (snap U m) = ∑ i : Fin (m+1), f (adder U i) := by
  induction m with
  | zero => simp [snap,addAll]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,snap,addAll,ih,add_comm]
    rfl

lemma picks_sum (U : History b) (m k : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    picks (snap U m) f k r =
      ∑ p : Fin k → Fin (m+1), f (r + ∑ j : Fin k, adder U (p j).val) := by
  induction k generalizing r with
  | zero => simp [picks]
  | succ k ih =>
    rw [picks,snap_sum,←Equiv.sum_comp (Fin.consEquiv
      (fun _ : Fin (k+1) => Fin (m+1))),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih]
    apply sum_congr rfl
    intro p _
    rw [Fin.sum_univ_succ]
    simp [Fin.consEquiv,add_assoc]

lemma preserves_values (U : Book b n) (p : Fin b → Fin (n+1)) {i : ℕ} (hi : i ≤ n) :
    adder (extend (snocRow b n (p,U))) i = adder (extend U) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [adder_succ,adder_succ,preserve U p hi,ih i (by omega) (by omega)]
      exact congrArg _ (sum_congr rfl fun j _ =>
        ih _ (extend U i j).isLt ((extend U i j).isLt.le.trans hi))

theorem snap_snoc (U : Book b n) (p : Fin b → Fin (n+1)) :
    snap (extend (snocRow b n (p,U))) (n+1) =
      (adder (extend U) n + ∑ j : Fin b, adder (extend U) (p j).val) :: snap (extend U) n := by
  let V := extend (snocRow b n (p,U))
  have e (i : ℕ) (hi : i ≤ n) : snap V i = snap (extend U) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [snap,snap,ih (by omega),show adder V (i+1) = _ from preserves_values U p hi]
  rw [snap,e n le_rfl,adder_succ,finalRow,preserves_values U p le_rfl]
  exact congrArg (fun z => (_ + z) :: snap (extend U) n)
    (sum_congr rfl fun j _ => preserves_values U p (Nat.le_of_lt_succ (p j).isLt))

theorem sum_step (b n : ℕ) (f : List ℕ → ℕ) :
    ∑ U : Book b n, picks (snap (extend U) n)
      (fun y => f (y :: snap (extend U) n)) b (adder (extend U) n) =
      ∑ V : Book b (n+1), f (snap (extend V) (n+1)) := by
  rw [←Equiv.sum_comp (snocRow b n),Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)
    (f:=fun p U => f (snap (extend (snocRow b n (p,U))) (n+1)))]
  apply sum_congr rfl
  intro U _
  rw [picks_sum]
  exact sum_congr rfl fun p _ => congrArg f (snap_snoc _ _).symm

def output (U : Book b n) := adder (extend U) n

theorem total (b n : ℕ) (f : ℕ → ℕ) :
    tally b f n [1] = ∑ U : Book b n, f (output U) := by
  have aux (j m : ℕ) :
      ∑ U : Book b m, tally b f j (snap (extend U) m) =
        ∑ V : Book b (m+j), f (output V) := by
    induction j generalizing m with
    | zero => simp only [Nat.add_zero,tally,head_snap,output]
    | succ j ih =>
      simp only [tally,head_snap]
      rw [sum_step b m (tally b f j),ih,Nat.succ_add,Nat.add_succ]
  have h := aux n 0
  rw [Nat.zero_add] at h
  simpa [snap,Book] using h

theorem total_packed (b n : ℕ) :
    packed b n = ∑ U : Book b n, 8192^output U := total b n (fun x => 8192^x)

theorem counts_intervals (U : Book b n) : Z (extend U) n = output U :=
  interval_representation _ _

end
end FirstBatch.IV.Checks
