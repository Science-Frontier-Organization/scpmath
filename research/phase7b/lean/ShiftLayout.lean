import FoldLaws

/- Numerical layout for the uniform verifier of the shift construction. -/
namespace Phase7B.Verifier
open Uniform Phase6B Phase6B.Boolean Phase6B.Ports Phase6B.Shift Phase6B.Explicit

abbrev m (n : Nat) := width (units n)
abbrev ell (n : Nat) := 4*units n
abbrev row (n : Nat) := ell n + degreeN*m n
abbrev word {n} (x : Tape n) := asPorts (units n) (extra n) x

def uT : Term := .div (.sub .len (.val 1)) (.val step)
def pT : Term := .mod (.sub .len (.val 1)) (.val step)
def mT : Term := .mul (.val Volume.block) (.mul (.val 64) uT)
def lT : Term := .mul (.val 4) uT
def wT : Term := .add lT (.mul (.val degreeN) mT)
def src (i : Term) : Term := .add (.val 1) i
def lastBits (i : Term) : Term := .add (src mT) i
def entry (j k : Term) : Term := .add (lastBits pT) (.add (.mul wT j) k)

variable {n : Nat}
theorem size (h : den ≤ n) : degreeN * row n + m n + 1 + extra n = n := by
  change lengthN (units n) (extra n) = n
  rw [progression,units,extra]
  have e := Nat.div_add_mod (n-1) step
  have p := den_pos
  omega

theorem bounds (h : den ≤ n) :
    m n ≤ n ∧ extra n ≤ n ∧ row n ≤ n ∧ ell n ≤ n ∧ degreeN ≤ n := by
  have e := size h
  have hd : 0 < degreeN := by decide
  have hl : 1 ≤ units n := by
    apply (Nat.le_div_iff_mul_le step_pos).mpr
    rw [Nat.one_mul]
    unfold den at h
    have ps := step_pos
    omega
  have w := Nat.le_mul_of_pos_left (row n) hd
  have r : 0 < row n := by unfold row ell; omega
  have d := Nat.le_mul_of_pos_right degreeN r
  have t : ell n ≤ row n := Nat.le_add_right .. 
  omega

theorem m_val (e : Env) : mT.eval e = m e.length := rfl
theorem w_val (e : Env) : wT.eval e = row e.length := rfl
theorem p_val (e : Env) : pT.eval e = extra e.length := rfl
theorem l_val (e : Env) : lT.eval e = ell e.length := rfl
theorem entry_val (e : Env) (j k) : (entry j k).eval e =
    1 + m e.length + extra e.length + (row e.length * j.eval e + k.eval e) := rfl

theorem coeff_val (x : Tape n) (e : Env) (he : e.length=n)
    (j : Fin degreeN) (t : Term) :
    (Formula.both and (.lt t wT) (.read (entry (.val j.val) t))).eval x e =
      pad (coeffs (word x) j) (t.eval e) := by
  simp only [Formula.eval,w_val,entry_val,Term.eval,he]
  change (decide (t.eval e < row n) && bits x _) = (if h : t.eval e < row n then
    coeffs (word x) j ⟨t.eval e,h⟩ else false)
  by_cases h : t.eval e < row n
  · rw [dif_pos h,decide_eq_true h,Bool.true_and]
    rfl
  · rw [dif_neg h,decide_eq_false h,Bool.false_and]

#print axioms bounds
#print axioms coeff_val
end Phase7B.Verifier
