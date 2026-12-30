import FirstBatch.IV.SampleLog

namespace FirstBatch.IV.Checks.Sample
open Real
noncomputable section

/-! Reduce logarithm enclosures to checks with natural numbers. -/

def denom : ℕ := 60 * S^6
def pos (a : ℕ) : ℕ := 128 * (60*a*S^5 + 20*a^3*S^3 + 12*a^5*S)
def neg (a : ℕ) : ℕ := 128 * (30*a^2*S^4 + 15*a^4*S^2 + 10*a^6)
def tol : ℕ := 6 * 10^78

lemma scaled (a : ℕ) :
    ↑(pos a) - (neg a:ℝ) = (denom:ℝ) * (128 * P ((a:ℝ)/S)) := by
  have h : (S:ℝ) ≠ 0 := by norm_num [S]
  unfold pos neg denom P
  push_cast
  field_simp
  ring

lemma tol_eq : (tol:ℝ) = denom * (1 / (10:ℝ)^13) := by
  norm_num [denom,S,tol]

structure Row where
  n : ℕ
  k : ℕ
  a : ℕ
  j : ℕ

def Row.check (r : Row) : Bool :=
  let x := r.a
  let k := r.k
  let c := 5429901112802
  rootBox r.n (2^k) x && decide (
    r.j * denom + 10^10 * (neg x + tol + k * (neg c + tol)) ≤
      10^10 * (pos x + k * pos c) ∧
    10^10 * (pos (x+1) + tol + k * (pos (c+1) + tol)) ≤
      (r.j+3) * denom + 10^10 * (neg (x+1) + k * neg (c+1)))

theorem Row.bound {r : Row} (h : r.check = true) :
    ↑r.j ≤ 10^10 * log r.n ∧ 10^10 * log r.n ≤ ↑r.j+3 := by
  rcases r with ⟨n,k,a,j⟩
  let c : ℕ := 5429901112802
  change (j:ℝ) ≤ 10^10 * log n ∧ 10^10 * log n ≤ (j:ℝ)+3
  change (rootBox n (2^k) a && decide
    (j * denom + 10^10 * (neg a + tol + k * (neg c + tol)) ≤
      10^10 * (pos a + k * pos c) ∧
    10^10 * (pos (a+1) + tol + k * (pos (c+1) + tol)) ≤
      (j+3) * denom + 10^10 * (neg (a+1) + k * neg (c+1)))) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hx,lo,hi⟩ := h
  have g := enclosed hx
  have f := two
  have d : 0 < (denom:ℝ) := by norm_num [denom,S]
  have dk := mul_nonneg d.le (Nat.cast_nonneg (α:=ℝ) k)
  have l : (j:ℝ)*denom + 10^10 * ((neg a:ℝ) + tol + k * ((neg c:ℝ) + tol)) ≤
      10^10 * ((pos a:ℝ) + k * (pos c:ℝ)) := by exact_mod_cast lo
  have u : 10^10 * ((pos (a+1):ℝ) + tol + k * ((pos (c+1):ℝ) + tol)) ≤
      ((j:ℝ)+3)*denom + 10^10 * ((neg (a+1):ℝ) + k * (neg (c+1):ℝ)) := by exact_mod_cast hi
  have e1 := scaled a
  have e2 := scaled (a+1)
  have t1 := congrArg (fun x : ℝ => (k:ℝ)*x) (scaled c)
  have t2 := congrArg (fun x : ℝ => (k:ℝ)*x) (scaled (c+1))
  dsimp only at t1 t2
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at g
  rw [Nat.cast_add,Nat.cast_one] at e2
  have cc : (c:ℝ) = 5429901112802 := by norm_num [c]
  have cp : ((c+1:ℕ):ℝ) = 5429901112803 := by norm_num [c]
  rw [cc] at t1
  rw [cp] at t2
  rw [tol_eq] at l u
  constructor
  · apply le_of_mul_le_mul_right _ d
    linarith only [l,e1,t1,mul_le_mul_of_nonneg_left f.1 dk,mul_le_mul_of_nonneg_left g.1 d.le]
  · apply le_of_mul_le_mul_right _ d
    linarith only [u,e2,t2,mul_le_mul_of_nonneg_left f.2 dk,mul_le_mul_of_nonneg_left g.2 d.le]

end
end FirstBatch.IV.Checks.Sample
