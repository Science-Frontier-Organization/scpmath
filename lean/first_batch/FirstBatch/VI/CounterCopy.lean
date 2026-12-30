import FirstBatch.VI.CounterMove

/-! # VI. A read-preserving copy using one temporary register -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function
variable {l : ℕ}

/-- Consume i, distributing its content to j and l. -/
def fork (i j l : ℕ) : Code :=
  .loop i (.seq (.dec i) (.seq (.inc j) (.inc l)))

def accumulate (i j l : ℕ) : Code :=
  .seq (clear l) (.seq (fork i j l) (transfer l i))

def copy (i j l : ℕ) : Code := .seq (clear j) (accumulate i j l)

@[simp] lemma det_fork (i j l) : (fork i j l).det = true := rfl
@[simp] lemma det_accumulate (i j l) : (accumulate i j l).det = true := rfl
@[simp] lemma det_copy (i j l) : (copy i j l).det = true := rfl

theorem exec_fork (r : R) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hj : r j + r i < k) (hl : r l + r i < k) :
    Exec k x (fork i j l) r
      (update (update (update r i 0) j (r j + r i)) l (r l + r i)) [] := by
  generalize e : r i = m at *
  induction m generalizing r with
  | zero =>
    have hu : update r i 0 = r := by simpa only [e] using update_eq_self i r
    rw [hu,Nat.add_zero,update_eq_self,Nat.add_zero,update_eq_self]
    exact .stop e
  | succ m ih =>
    have f := Exec.inc (k:=k) (x:=x) (update r i (r i-1)) j
      (by rw [update_of_ne ij.symm]; omega)
    rw [update_of_ne ij.symm] at f
    have g := Exec.inc (k:=k) (x:=x) (update (update r i (r i-1)) j (r j+1)) l
      (by rw [update_of_ne jl.symm,update_of_ne il.symm]; omega)
    rw [update_of_ne jl.symm,update_of_ne il.symm] at g
    have p := ih (update (update (update r i (r i-1)) j (r j+1)) l (r l+1))
      (by rw [update_of_ne il,update_of_ne ij,update_self]; omega)
      (by rw [update_of_ne jl,update_self]; omega)
      (by rw [update_self]; omega)
    rw [update_of_ne jl,update_self,update_self,
      show r j+1+m = r j+(m+1) by omega,show r l+1+m = r l+(m+1) by omega] at p
    have he :
        (update (update (update (update (update (update r i (r i-1)) j (r j+1)) l (r l+1))
          i 0) j (r j+(m+1))) l (r l+(m+1))) =
        update (update (update r i 0) j (r j+(m+1))) l (r l+(m+1)) := by
      funext u
      by_cases h₁ : u = i <;> by_cases h₂ : u = j <;> by_cases h₃ : u = l <;>
        simp only [update_apply,h₁,h₂,h₃,ite_true,ite_false]
    rw [he] at p
    exact .step (by omega) ((Exec.dec r i).before (f.before g)) p

theorem exec_accumulate (r : R) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (h : r j + r i < k) :
    Exec k x (accumulate i j l) r (update (update r l 0) j (r j+r i)) [] := by
  have p := exec_fork (x:=x) (k:=k) (update r l 0) ij il jl
    (by rw [update_of_ne jl,update_of_ne il]; exact h)
    (by rw [update_self,update_of_ne il,Nat.zero_add]; omega)
  rw [update_of_ne jl,update_of_ne il,update_self,Nat.zero_add] at p
  have d := exec_transfer (x:=x) (k:=k)
    (update (update (update (update r l 0) i 0) j (r j+r i)) l (r i)) il.symm
    (by rw [update_self,update_of_ne il,update_of_ne ij,update_self]; omega)
  rw [update_self,update_of_ne il,update_of_ne ij,update_self,Nat.zero_add,
    update_idem] at d
  have he : update (update (update (update (update r l 0) i 0) j (r j+r i)) l 0) i (r i) =
      update (update r l 0) j (r j+r i) := by
    rw [update_comm (β:=fun _ => ℕ) il.symm 0 (r i),
      update_comm (β:=fun _ => ℕ) ij.symm _ (r i),update_idem,
      update_comm il.symm,update_eq_self,update_comm jl,update_idem]
  rw [he] at d
  exact (exec_clear ..).before (p.before d)

theorem exec_copy (r : R) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (h : r i < k) :
    Exec k x (copy i j l) r (update (update r l 0) j (r i)) [] := by
  have p := exec_accumulate (x:=x) (k:=k) (update r j 0) ij il jl
    (by rw [update_self,update_of_ne ij,Nat.zero_add]; exact h)
  rw [update_self,update_of_ne ij,Nat.zero_add] at p
  have he : update (update (update r j 0) l 0) j (r i) = update (update r l 0) j (r i) := by
    rw [update_comm jl,update_idem]
  rw [he] at p
  exact (exec_clear ..).before p

end FirstBatch.VI.Counter
