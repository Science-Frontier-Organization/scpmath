import ShiftSeries

namespace Phase7B.Verifier
open Uniform Phase6B.Boolean Phase6B.Explicit Phase6B.Windows

def dataSum : Formula := .fold Bool.xor false mT (.read (src (.var 0)))
def padSum : Formula := .fold Bool.xor false pT (.read (lastBits (.var 0)))
def rowSum : Formula :=
  .fold Bool.xor false (.val degreeN)
    (.fold Bool.xor false wT (.read (entry (.var 1) (.var 0))))
def sealTest : Formula :=
  .both (fun a b => a == b) dataSum
    (.both Bool.xor (.read (.val 0)) (.both Bool.xor padSum rowSum))
def check : Formula :=
  .both and (.lt (.val (den-1)) .len) (.both and allZero sealTest)

variable {n : Nat} (x : Tape n)

theorem data_ok (big : den ≤ n) (e : Env) (he : e.length=n) :
    dataSum.eval x e = parity (List.finRange (m n)) (data (word x)) := by
  rw [dataSum,Formula.eval,m_val,he,Nat.min_eq_right (bounds big).1]
  apply sum_fin
  intro i
  rfl

theorem pad_ok (big : den ≤ n) (e : Env) (he : e.length=n) :
    padSum.eval x e = parity (List.finRange (extra n)) (padding (word x)) := by
  rw [padSum,Formula.eval,p_val,he,Nat.min_eq_right (bounds big).2.1]
  apply sum_fin
  intro i
  simp only [Formula.eval,lastBits,src,Term.eval,m_val,Env.push,he]
  rfl

theorem row_ok (big : den ≤ n) (e : Env) (he : e.length=n) :
    rowSum.eval x e = parity (List.finRange degreeN)
      (fun j => parity (List.finRange (row n)) (coeffs (word x) j)) := by
  rw [rowSum,Formula.eval,Term.eval,Nat.min_eq_right (bounds big).2.2.2.2]
  apply sum_fin
  intro j
  have hj : (e.push j.val).length=n := he
  rw [Formula.eval,w_val,hj,Nat.min_eq_right (bounds big).2.2.1]
  apply sum_fin
  intro i
  simp only [Formula.eval,entry_val,Term.eval,Env.push,he]
  rfl

theorem seal_ok (big : den ≤ n) (e : Env) (he : e.length=n) :
    sealTest.eval x e=true ↔ parity (List.finRange (m n)) (data (word x))=sealBit (word x) := by
  rw [sealTest,Formula.eval,beq_iff_eq,data_ok x big e he,Formula.eval,Formula.eval,
      Formula.eval,pad_ok x big e he,row_ok x big e he]
  rfl

theorem check_ok (e : Env) (he : e.length=n) :
    check.eval x e=true ↔ hard n x := by
  rw [check,Formula.eval,Formula.eval,Term.eval,Term.eval,he,Bool.and_eq_true,decide_eq_true_eq]
  have pd := den_pos
  rw [show den-1<n ↔ den≤n by omega,hard]
  apply and_congr_right
  intro big
  rw [Formula.eval,Bool.and_eq_true,all_ok x big e he,seal_ok x big e he]
  exact Iff.rfl

theorem realizes {f : Language} {a : Formula}
    (ok : ∀ n (x : Tape n), a.eval x (Program.initialEnv n)=true ↔ f n x) :
    (Program.test a).language=f := by
  funext n x
  exact propext ((Program.accepts_test a x).trans (ok n x))

theorem identity : (Program.test check).language = hard :=
  realizes (fun _ y => check_ok y _ rfl)

theorem in_L : L hard := ⟨Program.test check,rfl,identity⟩

#print axioms check_ok
#print axioms identity
#print axioms in_L
end Phase7B.Verifier
