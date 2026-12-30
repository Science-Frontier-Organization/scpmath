import FirstBatch.IV.DeleteFine

/-! # Combining the all-prefix errors in a single joint model -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n m p k : ℕ} {R : ℝ} {P : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)}

def totalError (n : ℕ) (R : ℝ) (z : Joint b) :=
  ((discLong n R z.x + gridLong b n R z.fine) +
    (error n R z.x + 2*(repeated n R z.x).card)) +
  (((z.added.card:ℝ) + diagCost b n z.fine) +
    fineCost (index b n) (shortPart b n R z.fine))

lemma diagCost_nonneg (b n : ℕ) (S : Config) : 0 ≤ diagCost b n S := Nat.cast_nonneg _

lemma totalError_nonneg (n : ℕ) (R : ℝ) (z : Joint b) : 0 ≤ totalError n R z :=
  add_nonneg (add_nonneg (add_nonneg (discLong_nonneg _ _ _) (gridLong_nonneg _ _ _ _))
    (add_nonneg (error_nonneg _ _ _) (by positivity)))
      (add_nonneg (add_nonneg (by positivity) (diagCost_nonneg _ _ _)) (fineCost_nonneg _ _))

theorem all_prefix {z : Joint b} (hb : 0 < b) (hR : 0 ≤ R) (h : Matched n R z)
    (hm : m ≤ n) : |L (path z.x) m - observed b n z.fine m| ≤ totalError n R z := by
  have h₁ := abs_le.mp (disc_delete R z.x hm)
  have h₂ := abs_le.mp (fine_delete hb hR z.fine hm)
  have h₃ := abs_le.mp (short_comparison h.1 (code_mono b (mesh b n)) h.2.2.1 h.2.2.2 m)
  rw [abs_le,totalError]
  unfold shortPart index at *
  constructor <;> linarith

def combine (k : ℕ) (x y : ℝ) := (2:ℝ)^k * (x+y)

lemma moment_add {Ω : Type*} {P : FiniteLaw Ω} {X Y : Ω → ℝ} {x y : ℝ}
    (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ ω, 0 ≤ Y ω)
    (h₁ : P.avg (fun ω => X ω ^ k) ≤ x) (h₂ : P.avg (fun ω => Y ω ^ k) ≤ y) :
    P.avg (fun ω => (X ω + Y ω)^k) ≤ combine k x y := by
  have h (ω : Ω) (_ : ω ∈ P.atoms) :
      (X ω + Y ω)^k ≤ (2:ℝ)^k * (X ω ^ k + Y ω ^ k) := by
    have he := abs_add_pow_le (X ω) (Y ω) k
    rwa [abs_of_nonneg (add_nonneg (hx ω) (hy ω)),abs_of_nonneg (hx ω),
      abs_of_nonneg (hy ω)] at he
  refine (P.avg_mono h).trans ?_
  rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,combine]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

def totalBound (b n p k : ℕ) :=
  let R := cutoff b p
  combine k
    (combine k
      (combine k (((n:ℝ)*b*((n:ℝ)+1)^2)^k * (3/4)^p)
        ((gridSize b n * ((n:ℝ)+1)^2)^k * (3/4)^p))
      (combine k (errorBound k n R) (2^k * repeatBound k b n R)))
    (combine k
      (combine k ((extraBound n R + k)^k) ((squareBound b n + k)^k))
      (fineBound b n R k))

theorem Coupling.total_moment (h : Coupling n (cutoff b p) P Q)
    (hb : 0 < b) (hk : 0 < k) :
    Q.avg (fun z => (totalError n (cutoff b p) z)^k) ≤ totalBound b n p k := by
  let R := cutoff b p
  have hR := cutoff_nonneg b p
  have h₁ := (h.draw (fun x => (discLong n R x)^k)).trans_le (discLong_moment h.slots hb hk)
  have h₂ := (h.grid (fun S => (gridLong b n R S)^k)).trans_le (gridLong_moment hb n p hk)
  have h₃ := (h.draw (fun x => (error n R x)^k)).trans_le (error_moment h.slots hb hR k)
  have h₄ : Q.avg (fun z => (2*((repeated n R z.x).card:ℝ))^k) ≤
      (2:ℝ)^k * repeatBound k b n R := by
    simp only [mul_pow]
    rw [FiniteLaw.avg_const_mul,h.draw (fun x => ((repeated n R x).card:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left (repeated_moment h.slots hb hR k) (by positivity)
  have h₅ := (h.extra (fun S => (S.card:ℝ)^k)).trans_le (padding_moment hb n hR k)
  have h₆ := (h.grid (fun S => (diagCost b n S)^k)).trans_le (diagonal_moments hb n k)
  have h₇ := (h.grid (fun S => (fineCost (index b n) (shortPart b n R S))^k)).trans_le
    (fine_moment hb n hR k)
  let A (z : Joint b) := discLong n R z.x
  let B (z : Joint b) := gridLong b n R z.fine
  let C (z : Joint b) := error n R z.x
  let D (z : Joint b) := 2*((repeated n R z.x).card:ℝ)
  let E (z : Joint b) : ℝ := z.added.card
  let F (z : Joint b) := diagCost b n z.fine
  let G (z : Joint b) := fineCost (index b n) (shortPart b n R z.fine)
  have hA (z) : 0 ≤ A z := discLong_nonneg _ _ _
  have hB (z) : 0 ≤ B z := gridLong_nonneg _ _ _ _
  have hC (z) : 0 ≤ C z := error_nonneg _ _ _
  have hD (z) : 0 ≤ D z := by unfold D; positivity
  have hE (z) : 0 ≤ E z := Nat.cast_nonneg _
  have hF (z) : 0 ≤ F z := diagCost_nonneg _ _ _
  have hG (z) : 0 ≤ G z := fineCost_nonneg _ _
  have hAB := moment_add hA hB h₁ h₂
  have hCD := moment_add hC hD h₃ h₄
  have hEF := moment_add hE hF h₅ h₆
  have hAB' (z) := add_nonneg (hA z) (hB z)
  have hCD' (z) := add_nonneg (hC z) (hD z)
  have hEF' (z) := add_nonneg (hE z) (hF z)
  exact moment_add (fun z => add_nonneg (hAB' z) (hCD' z))
    (fun z => add_nonneg (hEF' z) (hG z))
    (moment_add hAB' hCD' hAB hCD) (moment_add hEF' hG hEF h₇)

end
end FirstBatch.IV.ClockGrid
