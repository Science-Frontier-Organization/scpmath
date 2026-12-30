import FirstBatch.IV.DiscBlocks
import FirstBatch.IV.FineBlocks

/-! # Simultaneous moment bounds for all possible long-interval costs -/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {Ω : Type*} {n p k : ℕ} {P : FiniteLaw Ω}

lemma interiorSum_le (n : ℕ) (Long : ℕ → ℕ → Prop) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, g i j ≤ 1) : interiorSum n Long g ≤ ((n:ℝ)+1)^2 := by
  calc
    _ ≤ ∑ _i ∈ range (n+1), ∑ _j ∈ range (n+1), (1:ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      · exact hg i j
      · norm_num
    _ = _ := by simp [sq]; ring

lemma avg_interiorSum (Long : ℕ → ℕ → Prop) (g : ℕ → ℕ → Ω → ℝ)
    (hg : ∀ i j, j ≤ n → Long i j → P.avg (g i j) ≤ (3/4)^p) :
    P.avg (fun x => interiorSum n Long (fun i j => g i j x)) ≤
      ((n:ℝ)+1)^2 * (3/4)^p := by
  let T (i j) (x : Ω) := if Long i j then g i j x else 0
  change P.avg (fun x => ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), T i j x) ≤ _
  rw [FiniteLaw.avg_sum P _ (fun i x => ∑ j ∈ range (n+1), T i j x)]
  calc
    _ ≤ ∑ _i ∈ range (n+1), ∑ _j ∈ range (n+1), (3/4:ℝ)^p := by
      refine sum_le_sum fun i _ => ?_
      rw [FiniteLaw.avg_sum _ _ (T i)]
      refine sum_le_sum fun j hj => ?_
      by_cases h : Long i j
      · simpa [T,h] using hg i j (Nat.le_of_lt_succ (mem_range.mp hj)) h
      · simp [T,h]; positivity
    _ = _ := by simp [sq,mul_assoc]

lemma interiorSum_moment (Long : ℕ → ℕ → Prop) (g : ℕ → ℕ → Ω → ℝ)
    (hn : ∀ i j x, 0 ≤ g i j x) (hu : ∀ i j x, g i j x ≤ 1)
    (hg : ∀ i j, j ≤ n → Long i j → P.avg (g i j) ≤ (3/4)^p)
    (hk : 0 < k) (C : ℝ) (hc : 0 ≤ C) :
    P.avg (fun x => (C * interiorSum n Long (fun i j => g i j x))^k) ≤
      (C * ((n:ℝ)+1)^2)^k * (3/4)^p := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let W (x) := interiorSum n Long (fun i j => g i j x)
  have he (x) (_ : x ∈ P.atoms) :
      (C*W x)^(q+1) ≤ C^(q+1) * (((n:ℝ)+1)^2)^q * W x := by
    have h₁ : 0 ≤ W x := interiorSum_nonneg _ _ (fun i j => hn i j x)
    have h₂ : W x ≤ ((n:ℝ)+1)^2 := interiorSum_le _ _ (fun i j => hu i j x)
    rw [mul_pow,pow_succ (W x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ _) (by positivity)) h₁
  refine (P.avg_mono he).trans ?_
  rw [FiniteLaw.avg_const_mul]
  refine (mul_le_mul_of_nonneg_left (avg_interiorSum Long g hg) (by positivity)).trans ?_
  rw [mul_pow C]
  exact le_of_eq (by simp only [pow_succ]; ring)

namespace ClockGrid
open Slot Grid

variable {b : ℕ} {R : ℝ} {T : FiniteLaw (State b)}

def discWeight (n : ℕ) (R : ℝ) (x : State b) :=
  interiorSum n (Long b R) (fun i j => discG n R (i+1) j x)

def gridWeight (b n : ℕ) (R : ℝ) (S : Config) :=
  interiorSum n (Long b R) (fun i j => fineG b n R (i+1) j S)

def discLong (n : ℕ) (R : ℝ) (x : State b) := (n:ℝ)*b * discWeight n R x

def gridSize (b n : ℕ) : ℝ := ((horizon b n:ℝ) * mesh b n)^2

def gridLong (b n : ℕ) (R : ℝ) (S : Config) := gridSize b n * gridWeight b n R S

lemma discWeight_nonneg (n : ℕ) (R : ℝ) (x : State b) : 0 ≤ discWeight n R x :=
  interiorSum_nonneg _ _ fun _ _ => discG_nonneg _ _ _ _ _

lemma gridWeight_nonneg (b n : ℕ) (R : ℝ) (S : Config) : 0 ≤ gridWeight b n R S :=
  interiorSum_nonneg _ _ fun _ _ => (G_pos _).le

lemma discLong_nonneg (n : ℕ) (R : ℝ) (x : State b) : 0 ≤ discLong n R x :=
  mul_nonneg (by positivity) (discWeight_nonneg _ _ _)

lemma gridLong_nonneg (b n : ℕ) (R : ℝ) (S : Config) : 0 ≤ gridLong b n R S :=
  mul_nonneg (sq_nonneg _) (gridWeight_nonneg _ _ _ _)

lemma discLong_moment (h : Coupled b n (cutoff b p) T) (hb : 0 < b) (hk : 0 < k) :
    T.avg (fun x => (discLong n (cutoff b p) x)^k) ≤
      ((n:ℝ)*b * ((n:ℝ)+1)^2)^k * (3/4)^p :=
  interiorSum_moment _ (fun i j => discG n (cutoff b p) (i+1) j)
    (fun _ _ _ => discG_nonneg _ _ _ _ _) (fun _ _ _ => inverse_le _ _)
    (fun _ _ => discG_long h hb) hk _ (by positivity)

lemma gridLong_moment (hb : 0 < b) (n p : ℕ) (hk : 0 < k) :
    (fineLaw b n).avg (fun S => (gridLong b n (cutoff b p) S)^k) ≤
      (gridSize b n * ((n:ℝ)+1)^2)^k * (3/4)^p :=
  interiorSum_moment _ (fun i j => fineG b n (cutoff b p) (i+1) j)
    (fun _ _ _ => (G_pos _).le) (fun _ _ _ => G_le_one _)
    (fun _ _ => fineG_long hb) hk _ (sq_nonneg _)

end ClockGrid
end
end FirstBatch.IV
