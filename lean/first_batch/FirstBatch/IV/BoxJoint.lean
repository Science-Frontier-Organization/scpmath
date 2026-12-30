import FirstBatch.IV.BoxNorm
import FirstBatch.IV.BoxComparison
import FirstBatch.IV.PPPMatchFull

/-! # Proposition 5.1 on the original marked-slot probability space

This proof uses the exact cutoff and the Poisson batches of the paper.
Neither a rounded clock nor a change of the coupling with the exponent
is used in its construction.
-/

open MeasureTheory
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson.Marked
noncomputable section
open Boxes

variable {b n : ℕ} {p : ℝ}

def sampleError (b n : ℕ) :=
  ClockGrid.discrepancy b n (cloud b n) ∘ Boxes.attach (ptr b)

def longCharge (hb : 0 < b) (n : ℕ) :=
  Windows.charge hb (cloud b n) n (Windows.radius n) ∘ Boxes.attach (ptr b)

def diagonalCharge (b n : ℕ) := Windows.diagCost (cloud b n) b n

def collisions (b n : ℕ) := Collision.cost (cloud b n) b n

theorem sampleError_measurable (hb : 0 < b) (n : ℕ) :
    AEMeasurable (sampleError b n) (joint b n) := by
  have hx := ptr_law hb n
  exact (ClockGrid.discrepancy_ae (process hb n) (attach_exact hx).2.2 n).comp_quasiMeasurePreserving (attach_preserving hx).quasiMeasurePreserving

theorem four_stages (hb : 0 < b) (n : ℕ) :
    ∀ᵐ ω ∂joint b n, sampleError b n ω ≤
      (longCharge hb n ω + diagonalCharge b n ω) +
      ((cost₁ b n ω + cost₂ b n ω) + 4*collisions b n ω) := by
  filter_upwards [simultaneous (process hb n) hb n (ptr b),mismatch_le hb n] with ω h hu
  exact (h (Discrepancy.cutoff n)).trans
    (add_le_add le_rfl (add_le_add hu le_rfl))

theorem equation534 (hb : 0 < b) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (sampleError b n) (ENNReal.ofReal p) (joint b n) ∧
      eLpNorm (sampleError b n) (ENNReal.ofReal p) (joint b n) ≤
        ENNReal.ofReal (C * (1+Real.log (n+2)) ^ 5) := by
  obtain ⟨L,hL,hl⟩ := charge_uniform (Ω := Joint) hb hp
  obtain ⟨D,hD,hd⟩ := diag_uniform (Ω := Joint) hb hp
  have hc := Collision.factor_nonneg b ⌈p⌉₊
  refine ⟨(L + D) + ((c₁ p + c₂ p) + 4*Collision.factor b ⌈p⌉₊),
    add_nonneg (add_nonneg hL hD) (add_nonneg (add_nonneg (c₁_nonneg p) (c₂_nonneg p))
      (mul_nonneg (by norm_num) hc)),fun n => ?_⟩
  have h₀ := process hb n
  have h₁ : Controlled (joint b n) p n (cost₁ b n) (c₁ p) :=
    ⟨c₁_nonneg _,cost₁_bound hb hp n⟩
  have h₂ : Controlled (joint b n) p n (cost₂ b n) (c₂ p) :=
    ⟨c₂_nonneg _,cost₂_bound hb hp n⟩
  have h₃ : Controlled (joint b n) p n (collisions b n) (Collision.factor b ⌈p⌉₊) :=
    ⟨hc,Collision.lemma56 h₀ hb hp n⟩
  have h₄ := (hl _ _ _ n h₀ (ptr_law hb n)).add (hd _ _ n h₀) hp
  have h₅ := h₄.add ((h₁.add h₂ hp).add (h₃.four hp) hp) hp
  refine (h₅.mono (sampleError_measurable hb n) ?_).2
  filter_upwards [four_stages hb n] with ω hω
  rw [Real.norm_of_nonneg (show 0 ≤ sampleError b n ω from
    ClockGrid.discrepancy_nonneg _ _ _ _)]
  exact hω

/-- The two marginal laws and (5.1) simultaneously on the same space. -/
theorem proposition51 (hb : 0 < b) :
    (∀ n, MeasurePreserving (ptr b) (joint b n) (pointerLaw b) ∧
      Process (joint b n) (cloud b n) volume) ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      let X := fun ω => prefixMax (fun m => |L (history (ptr b ω)) m -
        F (cloud b n) ω (clock b (m+1))|) n
      MemLp X (ENNReal.ofReal p) (joint b n) ∧
      eLpNorm X (ENNReal.ofReal p) (joint b n) ≤
        ENNReal.ofReal (C * (1+Real.log (n+2)) ^ 5) :=
  ⟨fun n => ⟨ptr_law hb n,process hb n⟩,fun _ hp => equation534 hb hp⟩

end
end FirstBatch.IV.Poisson.Marked
