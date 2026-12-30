import FirstBatch.IV.Negligible
import FirstBatch.IV.GridPath

/-! # Comparing observation indices with the square-root clock -/

open Filter Topology

namespace FirstBatch.IV
noncomputable section

def speed (b : ℕ) := 2 * Real.sqrt b
def drift (b : ℕ) (μ : ℝ) := μ * speed b
def volatility (b : ℕ) (v : ℝ) := Real.sqrt (v * speed b)

lemma speed_nonneg (b : ℕ) : 0 ≤ speed b := by unfold speed; positivity
lemma speed_pos {b : ℕ} (hb : 0 < b) : 0 < speed b := by unfold speed; positivity
lemma drift_pos {b : ℕ} (hb : 0 < b) {μ : ℝ} (h : 0 < μ) : 0 < drift b μ :=
  mul_pos h (speed_pos hb)
lemma volatility_pos {b : ℕ} (hb : 0 < b) {v : ℝ} (h : 0 < v) : 0 < volatility b v :=
  Real.sqrt_pos.mpr (mul_pos h (speed_pos hb))

lemma drift_eq (b : ℕ) (μ : ℝ) : drift b μ = 2 * μ * Real.sqrt b := by
  unfold drift speed; ring

lemma volatility_sq (b : ℕ) {v : ℝ} (h : 0 ≤ v) :
    (volatility b v)^2 = 2 * v * Real.sqrt b := by
  rw [volatility,Real.sq_sqrt (mul_nonneg h (speed_nonneg b))]
  unfold speed; ring

namespace ClockGrid

def travel (b n : ℕ) (t : ℝ) := speed b * Real.sqrt (n*t)
def tolerance (b : ℕ) := speed b + 2

variable {b n i : ℕ} {t : ℝ}

lemma travel_mono (b n : ℕ) : Monotone (travel b n) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))) (speed_nonneg b)

@[simp] lemma travel_one (b n : ℕ) : travel b n 1 = clock b n := by
  rw [travel,mul_one]; rfl

lemma travel_eq (b n : ℕ) (t : ℝ) : travel b n t = clock b n * Real.sqrt t := by
  rw [travel,Real.sqrt_mul (Nat.cast_nonneg n),← mul_assoc]
  rfl

lemma tolerance_pos (b : ℕ) : 0 < tolerance b := add_pos_of_nonneg_of_pos (speed_nonneg b) (by norm_num)

lemma div_floor_le (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ⌊n*t⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2)

lemma observation_clock (b n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    travel b n t ≤ clock b (⌊n*t⌋₊+1) ∧
      clock b (⌊n*t⌋₊+1) ≤ travel b n t + speed b := by
  have hn := mul_nonneg (Nat.cast_nonneg n) ht.1
  change _ ≤ speed b * Real.sqrt _ ∧ speed b * Real.sqrt _ ≤ speed b * Real.sqrt (n*t) + _
  rw [Nat.cast_add,Nat.cast_one]
  refine ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.lt_floor_add_one _).le)
    (speed_nonneg b),?_⟩
  have h := Real.sqrt_le_iff.mpr (And.intro
    (show 0 ≤ Real.sqrt (n*t)+1 by positivity)
    (show (⌊n*t⌋₊:ℝ)+1 ≤ (Real.sqrt (n*t)+1)^2 by
      nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (n*t),Nat.floor_le hn]))
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h (speed_nonneg b)

lemma horizon_interval (b n : ℕ) :
    clock b n ≤ horizon b n ∧ (horizon b n:ℝ) ≤ clock b n + tolerance b := by
  have h := observation_clock b n (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one,Nat.floor_natCast,travel_one] at h
  unfold tolerance
  constructor <;> linarith [horizon_ge b n,horizon_le b n]

lemma travel_tendsto (hb : 0 < b) : Tendsto (clock b) atTop atTop :=
  (sqrt_tends_infty.comp tendsto_natCast_atTop_atTop).const_mul_atTop (speed_pos hb)

lemma horizon_tendsto (hb : 0 < b) : Tendsto (horizon b) atTop atTop := by
  have h : Tendsto (fun n => (horizon b n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (horizon_interval b n).1) (travel_tendsto hb)
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (k:ℝ))] with n hn
  exact_mod_cast hn

def inRange (b n : ℕ) (t : ℝ) (i : ℕ) :=
  i ≤ horizon b n ∧ |(i:ℝ) - travel b n t| ≤ tolerance b

/-- Lower and upper observation times for the exact mark, in integer physical units. -/
theorem bracket (b n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j : ℕ, inRange b n t i ∧ inRange b n t j ∧
      i * mesh b n ≤ mark b (mesh b n) (⌊n*t⌋₊+1) ∧
      mark b (mesh b n) (⌊n*t⌋₊+1) ≤ j * mesh b n := by
  let M := mesh b n
  let m := ⌊n*t⌋₊+1
  let s : ℝ := (mark b M m:ℝ)/M
  have hM : 0 < M := mesh_pos b n
  have hm : m ≤ n+1 := Nat.succ_le_succ (div_floor_le n ht)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ horizon b n := by
    rw [show s = _ / _ from rfl,div_le_iff₀ (by positivity)]
    exact_mod_cast mark_bound b (mesh_length b n) hm
  have hlow : travel b n t ≤ s := (observation_clock b n ht).1.trans (mark_lower b hM m)
  have hup : s ≤ travel b n t + speed b + 1 :=
    (mark_upper b hM m).trans (add_le_add (observation_clock b n ht).2
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hm.trans (mesh_length b n))))
  have hlo := Nat.floor_le hs
  have hhi := Nat.le_ceil s
  have hon := Nat.lt_floor_add_one s
  have hto := Nat.ceil_lt_add_one hs
  refine ⟨⌊s⌋₊,⌈s⌉₊,⟨Nat.floor_le_of_le hs',?_⟩,⟨Nat.ceil_le.mpr hs',?_⟩,?_,?_⟩
  · rw [abs_le,tolerance]
    constructor <;> linarith [speed_nonneg b]
  · rw [abs_le,tolerance]
    constructor <;> linarith [speed_nonneg b]
  · have := (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mp hlo
    exact_mod_cast this
  · have := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mp hhi
    exact_mod_cast this

def sampleTime (b n i : ℕ) := (i:ℝ)/horizon b n

lemma sampleTime_mem (hi : i ≤ horizon b n) : sampleTime b n i ∈ Set.Icc (0:ℝ) 1 := by
  have h := horizon_pos b n
  exact ⟨by unfold sampleTime; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

lemma sampleTime_close (ht : t ∈ Set.Icc (0:ℝ) 1) (hi : inRange b n t i) :
    |sampleTime b n i - Real.sqrt t| ≤ 2 * tolerance b / horizon b n := by
  have h := horizon_pos b n
  have h' : (horizon b n:ℝ) ≠ 0 := by positivity
  have h₁ := abs_le.mp hi.2
  rw [travel_eq] at h₁
  have h₂ := horizon_interval b n
  have h₃ := Real.sqrt_nonneg t
  have h₄ : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  rw [sampleTime,div_sub' h',abs_div,abs_of_pos (by positivity : 0 < (horizon b n:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith

end ClockGrid
end
end FirstBatch.IV
