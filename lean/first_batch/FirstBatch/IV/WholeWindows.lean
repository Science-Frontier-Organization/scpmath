import FirstBatch.IV.BlockTest
import FirstBatch.IV.Sampling
import Mathlib.MeasureTheory.Measure.Real

/-! # Fixed physical windows and a uniform probability of many occupied witnesses

The deterministic endpoints (2r)² have exact clock images at multiples
of 4√b. Every long interval has room for 4d complete windows after its
left endpoint cell, where d = floor(R/(8h)) and h = 4√b.
-/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open ClockGrid

def height (b : ℕ) := 2 * width b 0
def edge (r : ℕ) := (2*r)^2
def start (b i : ℕ) := ⌈clock b (i+1) / height b⌉₊
def depth (b : ℕ) (R : ℝ) := ⌊R / (8*height b)⌋₊
def run (b i : ℕ) (R : ℝ) :=
  Ico (start b i) (start b i + 4 * depth b R)

variable {b i j r : ℕ} {R : ℝ}

lemma height_ge (hb : 0 < b) : 4 ≤ height b := by
  unfold height; linarith [width_two hb]

lemma height_pos (hb : 0 < b) : 0 < height b := by linarith [height_ge hb]

lemma clock_edge (b r : ℕ) : clock b (edge r) = height b*r := by
  rw [clock,edge,Nat.cast_pow,Real.sqrt_sq (by positivity),height,initial_width]
  push_cast
  ring

lemma edge_strict : StrictMono edge := by
  intro r s h
  unfold edge
  exact Nat.pow_lt_pow_left (by omega) (by decide)

lemma edge_block (b r : ℕ) : Block b (edge r) (edge (r+1)) := by
  refine ⟨edge_strict (Nat.lt_succ_self r),?_,?_⟩
  · rw [clock_edge,clock_edge,Nat.cast_succ,height]; linarith
  · rw [clock_edge,clock_edge,Nat.cast_succ,height,stepSize]
    linarith [width_nonneg b 0]

lemma start_pos (hb : 0 < b) (i : ℕ) : 0 < start b i := by
  refine Nat.ceil_pos.mpr (div_pos ?_ (height_pos hb))
  unfold clock
  positivity

lemma depth_lower (hb : 0 < b) (hR : 16*height b ≤ R) :
    R / (16*height b) ≤ depth b R := by
  have hh := height_pos hb
  have hs := Nat.lt_floor_add_one (R / (8*height b))
  rw [div_lt_iff₀ (by positivity)] at hs
  rw [div_le_iff₀ (by positivity),depth]
  linarith

lemma run_left (hb : 0 < b) (hr : r ∈ run b i R) : i < edge r := by
  have hh := height_pos hb
  have h : clock b (i+1) ≤ clock b (edge r) := by
    rw [clock_edge,mul_comm]
    exact (div_le_iff₀ hh).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Ico.mp hr).1))
  exact (clock_strict hb).le_iff_le.mp h

lemma run_right (hb : 0 < b) (hR : 16*height b ≤ R)
    (hl : Long b R i j) (hr : r ∈ run b i R) : edge (r+1) < j := by
  have hh := height_pos hb
  have hs : (start b i:ℝ) < clock b (i+1) / height b + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (clock_nonneg _ _) hh.le)
  have hs' : ((start b i:ℝ)-1)*height b < clock b (i+1) :=
    (lt_div_iff₀ hh).mp (by linarith)
  have hR' : 0 ≤ R := le_trans (by positivity) hR
  have hd : (depth b R:ℝ) * (8*height b) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hu : (r+1:ℕ) ≤ start b i + 4 * depth b R := (mem_Ico.mp hr).2
  have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu) hh.le
  have hw := width_antitone hb (Nat.zero_le i)
  rw [width] at hw
  apply (clock_strict hb).lt_iff_lt.mp
  rw [clock_edge]
  rw [Nat.cast_add (start b i),Nat.cast_mul,Nat.cast_ofNat] at hu'
  linarith [hl.2,show height b = 2 * width b 0 from rfl]

lemma edge_separated (hb : 0 < b) (hrs : i < j) :
    clock b (edge (i+1)) ≤ clock b (edge j) :=
  (clock_strict hb).monotone (edge_strict.monotone hrs)

lemma run_size (b i : ℕ) (R : ℝ) : (run b i R).card = 4 * depth b R := by
  rw [run,Nat.card_Ico,Nat.add_sub_cancel_left]

lemma run_positive (hb : 0 < b) (hr : r ∈ run b i R) : 0 < r :=
  (start_pos hb i).trans_le (mem_Ico.mp hr).1

def occupied {Ω : Type*} (E : ℕ → Set Ω) (ω : Ω) (J : Finset ℕ) :=
  J.filter fun r => ω ∈ E r

def enough {Ω : Type*} (E : ℕ → Set Ω) (b n : ℕ) (R : ℝ) : Set Ω :=
  {ω | ∀ i ≤ n, depth b R ≤ (occupied E ω (run b i R)).card}

/-- Uniform lower occupancy hypothesis needed only for finite runs.
The bound is for simultaneous omissions on an arbitrary subcollection. -/
def RareEmpty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω) :=
  ∀ T : Finset ℕ, (∀ r ∈ T, 0 < r) →
    P.real {ω | ∀ r ∈ T, ω ∉ E r} ≤ (1/4:ℝ)^T.card

end
end FirstBatch.IV.Windows
