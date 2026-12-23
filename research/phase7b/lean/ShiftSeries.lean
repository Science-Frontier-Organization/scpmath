import ShiftLayout

/- The recursion here generates a finite piece of syntax. Its depth is the
   *constant* degreeN, and it is never indexed by the input length. -/
namespace Phase7B.Verifier
open Uniform Phase6B.Boolean Phase6B.Shift Phase6B.Explicit Phase6B.Windows Phase6B.Seeds

def series : Nat → Nat → Term → Formula
  | 0, _, _ => .literal false
  | r+1, j, t =>
      .both Bool.xor
        (.both and (.lt t wT) (.read (entry (.val j) t)))
        (.fold Bool.xor false mT
           (.both and (.read (src (.var 0))) (series r (j+1) (.add t.up (.var 0)))))

variable {n : Nat} (x : Tape n)

def rowsFrom (j r : Nat) (h : j+r=degreeN) : List Seq :=
  List.ofFn fun i : Fin r =>
    pad (coeffs (word x) ⟨j+i.val,Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt j) h⟩)

theorem rows_step (j r : Nat) (h : j+(r+1)=degreeN) :
    rowsFrom x j (r+1) h =
      pad (coeffs (word x) ⟨j,by omega⟩) :: rowsFrom x (j+1) r (by omega) := by
  unfold rowsFrom
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  have u : j+i.succ.val=j+1+i.val := by simp; omega
  exact congrArg (fun k => pad (coeffs (word x) k)) (Fin.ext u)

theorem series_ok (big : den ≤ n) (j r : Nat) (h : j+r=degreeN) (e : Env) (he : e.length=n)
    (t : Term) :
    (series r j t).eval x e = horner (data (word x)) (rowsFrom x j r h) (t.eval e) := by
  induction r generalizing j e t with
  | zero => rfl
  | succ r ih =>
    rw [series,Formula.eval,rows_step,horner,plus,coeff_val x e he ⟨j,by omega⟩]
    congr 1
    rw [Formula.eval,m_val,he,Nat.min_eq_right (bounds big).1]
    apply act_eq
    intro i
    rw [Formula.eval,Formula.eval,ih (j+1) (by omega) (e.push i.val) he]
    simp only [Term.eval, Term.lift]
    rfl

def allZero : Formula :=
  .fold and true lT (.both (fun a _ => !a) (series degreeN 0 (.var 0)) (.literal false))

theorem raw_test {a b c : Nat} (z : Seed a b c) (y : Bits a) (f : Nat → Bool)
    (h : ∀ i : Fin c, f i.val=horner y (table z) i.val) :
    foldBits and true (fun i => !(f i)) c=true ↔ raw z y := by
  rw [all_fin,raw,funext_iff]
  apply forall_congr'
  intro i
  rw [h,Bool.not_eq_true']
  rfl

theorem all_ok (big : den ≤ n) (e : Env) (he : e.length=n) :
    allZero.eval x e=true ↔ raw (coeffs (word x)) (data (word x)) := by
  have all : rowsFrom x 0 degreeN (by omega) = table (coeffs (word x)) := by
    unfold rowsFrom table
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun k => pad (coeffs (word x) k)) (Fin.ext (Nat.zero_add i.val))
  rw [allZero,Formula.eval,l_val,he,Nat.min_eq_right (bounds big).2.2.2.1]
  apply raw_test (coeffs (word x)) (data (word x))
    (fun i => (series degreeN 0 (.var 0)).eval x (e.push i))
  intro i
  rw [series_ok x big 0 degreeN (by omega) (e.push i.val) he,all]
  exact congrArg (horner (data (word x)) (table (coeffs (word x))))
    (show Term.eval (e.push i.val) (.var 0)=i.val from rfl)

#print axioms series_ok
#print axioms all_ok
end Phase7B.Verifier
