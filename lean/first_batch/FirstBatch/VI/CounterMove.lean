import FirstBatch.VI.CounterExec

/-! # VI. Unary register macros. Transfers specify the entire output file. -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

def clear (i : ℕ) : Code := .loop i (.dec i)
def addConst (i : ℕ) : ℕ → Code
  | 0 => .skip
  | m+1 => .seq (addConst i m) (.inc i)
def literal (i a : ℕ) : Code := .seq (clear i) (addConst i a)
def transfer (i j : ℕ) : Code := .loop i (.seq (.dec i) (.inc j))
def subtract (i j : ℕ) : Code := .loop i (.seq (.dec i) (.dec j))
def move (i j : ℕ) : Code := .seq (clear j) (transfer i j)

@[simp] theorem det_clear (i) : (clear i).det = true := rfl
@[simp] theorem det_addConst (i a) : (addConst i a).det = true := by
  induction a <;> simp [addConst,Code.det, *]
@[simp] theorem det_literal (i a) : (literal i a).det = true := by simp [literal,Code.det]
@[simp] theorem det_transfer (i j) : (transfer i j).det = true := rfl
@[simp] theorem det_subtract (i j) : (subtract i j).det = true := rfl
@[simp] theorem det_move (i j) : (move i j).det = true := rfl

theorem exec_clear (r : R) (i : ℕ) : Exec k x (clear i) r (update r i 0) [] := by
  generalize h : r i = m
  induction m generalizing r with
  | zero =>
    have e : update r i 0 = r := by simpa only [h] using update_eq_self i r
    rw [e]
    exact .stop h
  | succ m ih =>
    have p := ih (update r i (r i-1)) (by rw [update_self,h,Nat.add_sub_cancel])
    rw [update_idem] at p
    exact .step (by omega) (.dec r i) p

theorem exec_addConst (r : R) (h : r i + a < k) :
    Exec k x (addConst i a) r (update r i (r i + a)) [] := by
  induction a with
  | zero => rw [Nat.add_zero,update_eq_self]; exact .skip _
  | succ m ih =>
    have e := Exec.inc (k:=k) (x:=x) (update r i (r i + m)) i
      (by rw [update_self]; omega)
    rw [update_self,update_idem] at e
    exact (ih (by omega)).before e

theorem exec_literal (r : R) (i) (h : a < k) :
    Exec k x (literal i a) r (update r i a) [] := by
  have e := exec_addConst (k:=k) (x:=x) (i:=i) (a:=a) (update r i 0)
    (by rw [update_self,Nat.zero_add]; exact h)
  rw [update_self,Nat.zero_add,update_idem] at e
  exact (exec_clear r i).before e

theorem exec_transfer (r : R) (ij : i ≠ j) (h : r j + r i < k) :
    Exec k x (transfer i j) r (update (update r i 0) j (r j + r i)) [] := by
  generalize e : r i = m at *
  induction m generalizing r with
  | zero =>
    have hu : update r i 0 = r := by simpa only [e] using update_eq_self i r
    rw [hu,Nat.add_zero,update_eq_self]
    exact .stop e
  | succ m ih =>
    have f := Exec.inc (k:=k) (x:=x) (update r i (r i-1)) j
      (by rw [update_of_ne ij.symm]; omega)
    rw [update_of_ne ij.symm] at f
    have g := ih (update (update r i (r i-1)) j (r j+1))
      (by rw [update_of_ne ij,update_self]; omega) (by rw [update_self]; omega)
    rw [update_self,update_comm ij.symm,update_idem,update_idem] at g
    rw [show r j+1+m = r j+(m+1) by omega] at g
    exact .step (by omega) ((Exec.dec r i).before f) g

theorem exec_subtract (r : R) (ij : i ≠ j) :
    Exec k x (subtract i j) r (update (update r i 0) j (r j - r i)) [] := by
  generalize e : r i = m
  induction m generalizing r with
  | zero =>
    have hu : update r i 0 = r := by simpa only [e] using update_eq_self i r
    rw [hu,Nat.sub_zero,update_eq_self]
    exact .stop e
  | succ m ih =>
    have f := Exec.dec (k:=k) (x:=x) (update r i (r i-1)) j
    rw [update_of_ne ij.symm] at f
    have g := ih (update (update r i (r i-1)) j (r j-1))
      (by rw [update_of_ne ij,update_self]; omega)
    rw [update_self,update_comm ij.symm,update_idem,update_idem] at g
    rw [show r j-1-m = r j-(m+1) by omega] at g
    exact .step (by omega) ((Exec.dec r i).before f) g

theorem exec_move (r : R) (ij : i ≠ j) (h : r i < k) :
    Exec k x (move i j) r (update (update r i 0) j (r i)) [] := by
  have e := exec_transfer (x:=x) (k:=k) (update r j 0) ij
    (by rw [update_self,update_of_ne ij,Nat.zero_add]; exact h)
  rw [update_self,update_of_ne ij,Nat.zero_add,update_comm ij.symm,update_idem] at e
  exact (exec_clear r j).before e

end FirstBatch.VI.Counter
