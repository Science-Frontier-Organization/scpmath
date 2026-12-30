import FirstBatch.VI.Roots

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

namespace Bisection

/-! Appendix C, the binary search construction. Both endpoints are in
one polynomially bounded register. Complementing the upper endpoint
makes the starting interval have code zero, including at n = 0. -/

def top (d n : ℕ) := (n+1)^d
def radix (d n : ℕ) := top d n + 1
def store (d n l r : ℕ) := radix d n*l+(top d n-r)
def lo (d n s : ℕ) := s/radix d n
def hi (d n s : ℕ) := top d n-s%radix d n
def mid (d n s : ℕ) := (lo d n s + hi d n s)/2

variable {d n l r : ℕ}

theorem encodes (h : r ≤ top d n) :
    lo d n (store d n l r) = l ∧ hi d n (store d n l r) = r ∧
    mid d n (store d n l r) = (l+r)/2 := by
  have p : 0 < radix d n := Nat.succ_pos _
  have g : top d n-r < radix d n := Nat.lt_succ_of_le (Nat.sub_le _ _)
  simp only [lo,hi,mid,store,Nat.mul_add_div p,Nat.mul_add_mod,
    Nat.div_eq_of_lt g,Nat.mod_eq_of_lt g,Nat.sub_sub_self h,add_zero,and_self]

lemma base_le (d n) : radix d n ≤ (n+2)^(d+1) := by
  have a := Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) d
  have b : 1 ≤ (n+2)^d := Nat.pow_pos (by omega)
  rw [radix,top,pow_succ,mul_add]
  omega

def size (d : ℕ) := (d+1)*2

theorem store_lt (a : l ≤ top d n) : store d n l r < (n+2)^(size d) := by
  have h : top d n-r < radix d n := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have e : store d n l r < radix d n*(l+1) := by
    rw [store,Nat.mul_succ]
    exact Nat.add_lt_add_left h _
  rw [size,pow_mul,pow_two]
  exact e.trans_le (Nat.mul_le_mul (base_le ..) ((Nat.succ_le_succ a).trans (base_le ..)))

theorem top_term {e : Env → ℕ} (a : Num e) (d : ℕ) :
    Num (fun r => top d (e r)) :=
  (a.add (Num.k 1)).pow d

theorem low (d : ℕ) : Binary (lo d) :=
  fun a b => b.div ((top_term a d).add (Num.k 1))
theorem high (d : ℕ) : Binary (hi d) :=
  fun a b => (top_term a d).sub (b.mod ((top_term a d).add (Num.k 1)))
theorem middle (d : ℕ) : Binary (mid d) :=
  fun a b => ((low d a b).add (high d a b)).div (Num.k 2)
theorem save {v w e : Env → ℕ} (d : ℕ) (a : Num e) (b : Num v) (c : Num w) :
    Num (fun r => store d (e r) (v r) (w r)) :=
  (((top_term a d).add (Num.k 1)).mul b).add ((top_term a d).sub c)

variable {test : ℕ → ℕ → ℕ}

def search (d : ℕ) (t : Binary test) : Loop where
  exponent := size d
  test n s := hi d n s - lo d n s
  move n s :=
    if test n (mid d n s) = 0 then store d n (lo d n s) (mid d n s)
    else store d n (mid d n s+1) (hi d n s)
  out := lo d
  test_term := fun a b => (high d a b).sub (low d a b)
  move_term := fun a b =>
    ((t a (middle d a b)).eq (Num.k 0)).pick
      (save d a (low d a b) (middle d a b))
      (save d a ((middle d a b).add (Num.k 1)) (high d a b))
  out_term := low d

/-- A clocked derivation also counts the number of iterations. -/
inductive Within (A : Loop) (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | done {s v} : s < A.space n → A.test n s = 0 → Within A n v s (A.out n s)
  | step {s v m} : s < A.space n → A.test n s ≠ 0 → Within A n v (A.move n s) m →
      Within A n (v+1) s m

theorem Within.run {A : Loop} {v s m} (z : Within A n v s m) : A.Run n s m := by
  induction z with
  | done h q => exact .stop h q
  | step h q _ ih => exact .step h q ih

theorem succeeds (t : Binary test) {m : ℕ} (ok : ∀ s, test n s = 0 ↔ m ≤ s)
    (a : l ≤ m) (b : m ≤ r) (cap : r ≤ top d n)
    (v : ℕ) (hv : r-l < 2^v) :
    Within (search d t) n v (store d n l r) m := by
  induction v generalizing l r with
  | zero =>
    rw [pow_zero] at hv
    have fit := store_lt (r:=r) (a.trans (b.trans cap))
    obtain ⟨le,he,_⟩ := encodes (l:=l) cap
    have eq : m = (search d t).out n (store d n l r) := by
      change m = lo _ _ _
      rw [le]
      omega
    rw [eq]
    apply Within.done fit
    change hi _ _ _ - lo _ _ _ = 0
    rw [he,le]
    omega
  | succ v ih =>
    obtain ⟨le,he,me⟩ := encodes (l:=l) cap
    have fit := store_lt (r:=r) (a.trans (b.trans cap))
    by_cases z : l=r
    · have eq : m = (search d t).out n (store d n l r) := by
        change m = lo _ _ _
        rw [le]
        omega
      rw [eq]
      apply Within.done fit
      change hi _ _ _ - lo _ _ _ = 0
      rw [he,le]
      omega
    · apply Within.step fit
      · change hi _ _ _ - lo _ _ _ ≠ 0
        rw [he,le]
        omega
      rw [pow_succ] at hv
      simp only [search,le,he,me,ok]
      split
      · exact ih a (by omega) (by omega) (by omega)
      · exact ih (by omega) b cap (by omega)

#print axioms succeeds
end Bisection
end
end FirstBatch.VI
