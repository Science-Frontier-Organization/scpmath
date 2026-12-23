import Tables

namespace Phase7B.Uniform
open Table

def powerWord : Nat → Term
  | 0 => .val 1
  | i+1 => .mul (powerWord i) (.add .len (.val 2))

theorem powerWord_ok (e : Env) (k : Nat) : (powerWord k).eval e = (e.length+2)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powerWord,Term.eval,ih,Nat.pow_succ]; rfl

def eqVal (k : Nat) : Formula := .both (fun a b => a && !b)
   (.lt .state (.val (k+1))) (.lt .state (.val k))

theorem eqVal_ok {n} (x : Tape n) (e : Env) (k) :
    (eqVal k).eval x e=true ↔ e.here=k := by
  simp [eqVal, Formula.eval, Term.eval]
  omega

namespace Program
variable (P : Program) {n : Nat}
def clip (t : Term) := Term.cond t (powerWord (P.power+2)) t (.val 2)
def stepCell : Expr :=
  .ite (eqVal 1) (.atom (.literal true))
    (.ite (eqVal 2) (.atom (.literal false))
      (.any P.guesses (.ite P.guard (.old (P.clip P.yes)) (.old (P.clip P.no)))))
def table : Table.Machine := ⟨P.power+2,P.power+2,P.stepCell⟩
def bit (x : Tape n) (i : Nat) (q : P.Q n) := fetch (P.table.row x i) q.val

theorem clip_ok (q : P.Q n) (v : P.V n) (b : Bool) :
    (P.clip (if b then P.yes else P.no)).eval (P.env n q v) = (P.next n q v b).val := by
  rw [clip,Term.eval,powerWord_ok]
  simp only [env,next,cap,Term.eval]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp_all [noState]

theorem successor (x : Tape n) (i : Nat) (q : P.Q n) :
    P.bit x (i+1) q=true ↔ q=P.yesState n ∨
      (P.active n q ∧ ∃ v : P.V n,
        P.bit x i (P.next n q v (P.guard.eval x (P.env n q v)))=true) := by
  unfold bit
  rw [P.table.update_eq x i q]
  change P.stepCell.eval x _ _ = true ↔ _
  have h1 := eqVal_ok x (Machine.slot n q.val) 1
  have h2 := eqVal_ok x (Machine.slot n q.val) 2
  change _ ↔ q.val=1 at h1
  change _ ↔ q.val=2 at h2
  rw [stepCell,Expr.eval]
  by_cases ho : q.val=1
  · rw [if_pos (h1.mpr ho)]
    exact ⟨fun _ => .inl (Fin.ext ho),fun _ => rfl⟩
  · have hy : q≠P.yesState n := fun h => ho (congrArg Fin.val h)
    rw [if_neg (mt h1.mp ho),Expr.eval,or_iff_right hy]
    by_cases ht : q.val=2
    · rw [if_pos (h2.mpr ht)]
      exact ⟨fun h => False.elim (Bool.false_ne_true h),fun h => False.elim (h.1.2 ht)⟩
    · rw [if_neg (mt h2.mp ht),and_iff_right (show P.active n q from ⟨ho,ht⟩),
        Expr.eval,List.any_eq_true]
      apply exists_congr
      intro v
      rw [and_iff_right (fins_full v),Expr.eval]
      have e : choose (Machine.slot n q.val) v.val = P.env n q v := rfl
      rw [e,←P.clip_ok]
      cases P.guard.eval x (P.env n q v) <;> rfl

theorem zero (x : Tape n) (q : P.Q n) : P.bit x 0 q=false := by
  simp [bit,Machine.row,fetch]

#print axioms successor
end Program
end Phase7B.Uniform
