import FirstBatch.V.Protocol

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- The single-visit, finite-horizon subclass used for the two upper
bounds. Each offer is known from earlier responses and the seed tape.
It is executed one unit at a time, stopping at the very first arrival. -/
structure Plan (D : Cap) (B : ℝ) (f : Path → ℝ) where
  offer : Path → ℕ → ℕ
  meas : ∀ i, Measurable fun w => offer w i
  output : Measurable f
  finite : ∃ N, ∀ w i, N ≤ i → offer w i = 0
  cap : ∀ w i, inCap D (offer w i)
  budget : ∀ w (s : Finset ℕ), (∑ i ∈ s, (billed (time w i) (offer w i):ℝ)) ≤ B
  causal : ∀ w v i, seeds w v → (∀ j < i, matchAt w v j (offer w j)) → offer v i = offer w i
  readout : ∀ w v, seeds w v → (∀ i, matchAt w v i (offer w i)) → f v = f w

variable {D : Cap} {B : ℝ} {f : Path → ℝ}

theorem inCap_smaller {j k : ℕ} (h : inCap D k) (e : j ≤ k) : inCap D j := by
  cases D with
  | none => exact le_rfl
  | some d => exact e.trans h

theorem zero_cap (D : Cap) : inCap D 0 := Nat.zero_le _

theorem time_meas (i : ℕ) : Measurable fun w : Path => time w i :=
  (measurable_pi_apply _).fst.fst

namespace Plan
variable (p : Plan D B f)

def paid (w : Path) (i : ℕ) := billed (time w i) (p.offer w i)

theorem pass (w v : Path) (h : ∀ i, matchAt w v i (p.paid w i)) :
    ∀ i, matchAt w v i (p.offer w i) :=
  fun i => record_extended (h i)

def allocation : Allocation D B f where
  effort := p.paid
  meas i := (measurable_of_countable (fun z : ℕ × ℕ => billed z.1 z.2)).comp
    ((time_meas i).prodMk (p.meas i))
  output := p.output
  cap w i := inCap_smaller (p.cap w i) (billed_le _ _)
  budget := p.budget
  stable w v e h := by
    have g := p.pass w v h
    refine ⟨?_,p.readout w v e g⟩
    funext i
    unfold paid
    rw [p.causal w v i e (fun j _ => g j)]
    exact congrArg Prod.fst (g i)

def constant (D : Cap) (hb : 0 ≤ B) (y : ℝ) : Plan D B (fun _ => y) where
  offer _ _ := 0
  meas _ := measurable_const
  output := measurable_const
  finite := ⟨0,fun _ _ _ => rfl⟩
  cap _ _ := zero_cap D
  budget w s := by simpa [billed_zero]
  causal _ _ _ _ _ := rfl
  readout _ _ _ _ := rfl

end Plan

end
end FirstBatch.V
