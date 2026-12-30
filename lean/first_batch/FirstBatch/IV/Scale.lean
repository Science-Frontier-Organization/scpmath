import FirstBatch.IV.LongClock

/-! # Polynomial and logarithmic scales used for global moment estimates -/

open Filter Topology

namespace FirstBatch.IV.ClockGrid
noncomputable section

structure Scale where
  value : ℕ → ℝ
  one : ∀ n, 1 ≤ value n

def Bound (s : Scale) (k : ℕ) (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 0 ≤ f n ∧ f n ≤ C * (s.value n)^k

namespace Bound

variable {s : Scale} {k l : ℕ} {f g : ℕ → ℝ}

lemma of_le (h : Bound s k g) (hn : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) :
    Bound s k f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => ⟨hn n,(hle n).trans (h n).2⟩⟩

lemma widen (h : Bound s k f) (hkl : k ≤ l) : Bound s l f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => ⟨(h n).1,(h n).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.one n) hkl) hC)⟩⟩

lemma const (s : Scale) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Bound s k (fun _ => c) :=
  ⟨c,hc,fun n => ⟨hc,le_mul_of_one_le_right hc (one_le_pow₀ (s.one n))⟩⟩

lemma add (h : Bound s k f) (h' : Bound s k g) : Bound s k (fun n => f n + g n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  exact ⟨C+D,add_nonneg hC hD,fun n => ⟨add_nonneg (h n).1 (h' n).1,by
    rw [add_mul]; exact add_le_add (h n).2 (h' n).2⟩⟩

lemma mul (h : Bound s k f) (h' : Bound s l g) : Bound s (k+l) (fun n => f n * g n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C*D,mul_nonneg hC hD,fun n => ⟨mul_nonneg (h n).1 (h' n).1,?_⟩⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h n).2 (h' n).2 (h' n).1 ((h n).1.trans (h n).2)

lemma left (h : Bound s k f) {c : ℝ} (hc : 0 ≤ c) : Bound s k (fun n => c * f n) := by
  simpa using (const s 0 hc).mul h

lemma right (h : Bound s k f) {c : ℝ} (hc : 0 ≤ c) : Bound s k (fun n => f n * c) := by
  exact h.mul (const s 0 hc)

lemma div (h : Bound s k f) {c : ℝ} (hc : 0 ≤ c) : Bound s k (fun n => f n / c) := by
  simpa only [div_eq_mul_inv] using h.right (inv_nonneg.mpr hc)

lemma pow (h : Bound s k f) (d : ℕ) : Bound s (k*d) (fun n => (f n)^d) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^d,pow_nonneg hC d,fun n => ⟨pow_nonneg (h n).1 d,?_⟩⟩
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (h n).1 (h n).2 _

lemma self (s : Scale) : Bound s 1 s.value := by
  refine ⟨1,zero_le_one,fun n => ⟨zero_le_one.trans (s.one n),?_⟩⟩
  simp

end Bound

def sizeScale : Scale := ⟨fun n => (n:ℝ)+2,fun n => by change 1 ≤ (n:ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
def ell (n : ℕ) := 1 + Real.log (n+2)
def logScale : Scale :=
  ⟨ell,fun n => le_add_of_nonneg_right (Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

def depth (n : ℕ) := ⌈Real.log (n+2) ^ 2⌉₊
def rangeLimit (b n : ℕ) := cutoff b (depth n)

lemma ell_ge (n : ℕ) : 1 ≤ ell n := logScale.one n

lemma ell_pos (n : ℕ) : 0 < ell n := zero_lt_one.trans_le (ell_ge n)

lemma logSize_bound : Bound logScale 1 (fun n => 1 + Real.log (n+1)) := by
  refine (Bound.self logScale).of_le (fun n => ?_) (fun n => ?_)
  · exact add_nonneg zero_le_one (Real.log_nonneg (by simp))
  · exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

lemma depth_bound : Bound logScale 2 (fun n => (depth n:ℝ)) := by
  have h : Bound logScale 2 (fun n => (ell n)^2 + 1) :=
    ((Bound.self logScale).pow 2).add (Bound.const _ _ zero_le_one)
  refine h.of_le (fun n => Nat.cast_nonneg _) (fun n => ?_)
  refine (Nat.ceil_lt_add_one (sq_nonneg (Real.log (n+2)))).le.trans ?_
  unfold ell
  nlinarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]

lemma rangeLimit_bound (b : ℕ) : Bound logScale 2 (rangeLimit b) :=
  (depth_bound.add (Bound.const _ _ zero_le_one)).right (stepSize_nonneg _)

lemma size_bound : Bound sizeScale 1 (fun n => (n:ℝ)) :=
  (Bound.self _).of_le (fun _ => Nat.cast_nonneg _) fun _ => le_add_of_nonneg_right (by norm_num)

lemma size_succ_bound : Bound sizeScale 1 (fun n => (n:ℝ)+1) :=
  size_bound.add (Bound.const _ _ zero_le_one)

lemma horizon_bound (b : ℕ) : Bound sizeScale 1 (fun n => (horizon b n:ℝ)) := by
  have h : Bound sizeScale 1 (fun n => clock b (n+1) + 2) := by
    refine Bound.add (Bound.left (c := 2 * Real.sqrt b) ?_ (by positivity)) (Bound.const _ _ (by norm_num))
    refine size_succ_bound.of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
    rw [Nat.cast_add,Nat.cast_one,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  exact h.of_le (fun _ => Nat.cast_nonneg _) (horizon_le b)

lemma mesh_bound (b : ℕ) : Bound sizeScale 3 (fun n => (mesh b n:ℝ)) := by
  have h := ((horizon_bound b).pow 3).add ((size_succ_bound.pow 2).mul (horizon_bound b))
  simpa only [mesh,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one] using h

end
end FirstBatch.IV.ClockGrid
