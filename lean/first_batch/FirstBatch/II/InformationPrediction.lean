import FirstBatch.II.InformationChannel

/-!
# Predicting a coordinate after observing a message

The best predictor compares two posterior error probabilities and is
optimal even against randomized predictions. The entropy of the bit is
the entropy of its error flag, giving the binary conditional bound.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

def miss (p : Law (Bits k)) (j : Fin k) (v : Bool) :=
  p.mean (fun z => err v (z j))

theorem miss_bounds (p : Law (Bits k)) (j : Fin k) (v : Bool) :
    0 ≤ miss p j v ∧ miss p j v ≤ 1 := by
  refine ⟨p.mean_nonneg (fun z => err_nonneg _ _),?_⟩
  exact (p.mono (f := fun z => err v (z j)) (g := fun _ => 1)
    (by intro z; dsimp only [err]; split <;> simp)).trans_eq (p.mean_const _)

theorem entropy_as_error (p : Law (Bits k)) (j : Fin k) (v : Bool) :
    H (coordinate p j) = h₂ (miss p j v) := by
  rw [bit_entropy _ v,coordinate,Law.map_mean]
  rfl

def predict (p : Law (Bits k)) (j : Fin k) : Bool :=
  if miss p j false ≤ miss p j true then false else true

theorem predict_min (p : Law (Bits k)) (j : Fin k) :
    miss p j (predict p j) = min (miss p j false) (miss p j true) := by
  unfold predict
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem optimal_prediction (p : Law (Bits k)) (j : Fin k) (d : Law Bool) :
    miss p j (predict p j) ≤ d.mean (miss p j) := by
  rw [predict_min]
  exact (d.mean_const _).symm.trans_le (d.mono (by
    intro v
    cases v
    · exact min_le_left ..
    · exact min_le_right ..))

theorem mean_swap {Y : Type} [Fintype Y] (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    p.mean (fun x => q.mean (f x)) = q.mean (fun y => p.mean (fun x => f x y)) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

variable (a : Channel k b)

/-- Mean optimal error at a fixed public seed. -/
def bestError (j : Fin k) :=
  (sent a).mean (fun m => miss (posterior a m) j (predict (posterior a m) j))

theorem bestError_bounds (j : Fin k) :
    0 ≤ bestError a j ∧ bestError a j ≤ 1 := by
  let f := fun m => miss (posterior a m) j (predict (posterior a m) j)
  exact ⟨(sent a).mean_nonneg (f := f) (fun _ => (miss_bounds ..).1),
    ((sent a).mono (f := f) (g := fun _ => 1)
      (fun _ => (miss_bounds ..).2)).trans_eq ((sent a).mean_const 1)⟩

theorem afterBit_le (j : Fin k) : afterBit a j ≤ h₂ (bestError a j) := by
  let f := fun m => miss (posterior a m) j (predict (posterior a m) j)
  calc
    afterBit a j = (sent a).mean (fun m => h₂ (f m)) := by
      exact mean_congr _ (fun _ _ => entropy_as_error _ _ _)
    _ ≤ _ := mean_h₂_le _ f (fun m => miss_bounds ..)

/-- Independent extra coins of the decoder are allowed here, without
enlarging the public seed or the message. -/
abbrev Decoder (k b : ℕ) := Bits b → Fin k → Law Bool

def risk (d : Decoder k b) (z : Bits k) (j : Fin k) :=
  (a z).mean (fun m => (d m j).mean (fun v => err v (z j)))

theorem bestError_le (d : Decoder k b) (j : Fin k) :
    bestError a j ≤ (fair k).mean (fun z => risk a d z j) := by
  let f := fun (z : Bits k) (m : Bits b) => (d m j).mean (fun v => err v (z j))
  calc
    bestError a j ≤ (sent a).mean (fun m => (d m j).mean (miss (posterior a m) j)) :=
      (sent a).mono (fun m => optimal_prediction _ _ _)
    _ = (sent a).mean (fun m => (posterior a m).mean (fun z => f z m)) :=
      mean_congr _ (fun m _ => mean_swap (d m j) (posterior a m) (fun v z => err v (z j)))
    _ = _ := bayes_mean a f

theorem bestError_attained (j : Fin k) :
    bestError a j = (fair k).mean (fun z =>
      (a z).mean (fun m => err (predict (posterior a m) j) (z j))) :=
  bayes_mean a (fun z m => err (predict (posterior a m) j) (z j))

def deterministic (d : Bits b → Bits k) : Decoder k b :=
  fun m j => Law.pure (d m j)

@[simp] theorem risk_deterministic (d : Bits b → Bits k) (z : Bits k) (j : Fin k) :
    risk a (deterministic d) z j = (a z).mean (fun m => err (d m j) (z j)) := by
  simp only [risk,deterministic,Law.pure_mean]

end
end FirstBatch.II.Information
