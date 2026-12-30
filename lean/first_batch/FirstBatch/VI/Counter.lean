import ProbeNormal
import Mathlib.Logic.Function.Basic

/-! A fixed counter language with no arithmetic primitives beyond successor,
saturating predecessor and a zero test. `query i` consumes the address in i.
An overflowing increment is stuck, never an accepting transition. -/
namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

abbrev R := ℕ → ℕ
def init (n : ℕ) : R := Function.update (fun _ => 0) 0 n

inductive Code
  | skip
  | inc (i : ℕ)
  | dec (i : ℕ)
  | query (i : ℕ)
  | seq (a b : Code)
  | cond (i : ℕ) (z nz : Code)
  | loop (i : ℕ) (body : Code)
  | pick (a b : Code)

def Code.det : Code → Bool
  | .pick _ _ => false
  | .seq a b | .cond _ a b => a.det && b.det
  | .loop _ a => a.det
  | _ => true

inductive Exec (k : ℕ) {n : ℕ} (x : Tape n) : Code → R → R → List (Fin n) → Prop
  | skip (r) : Exec k x .skip r r []
  | inc (r : R) (i) : r i + 1 < k →
      Exec k x (.inc i) r (Function.update r i (r i + 1)) []
  | dec (r : R) (i) : Exec k x (.dec i) r (Function.update r i (r i - 1)) []
  | query (r : R) (i) : Exec k x (.query i) r
      (Function.update r i (bits x (r i)).toNat) (ask n (r i))
  | seq {a b r s u t w} : Exec k x a r s t → Exec k x b s u w →
      Exec k x (.seq a b) r u (t ++ w)
  | zero {i z nz} {r : R} {s t} : r i = 0 → Exec k x z r s t →
      Exec k x (.cond i z nz) r s t
  | pos {i z nz} {r : R} {s t} : r i ≠ 0 → Exec k x nz r s t →
      Exec k x (.cond i z nz) r s t
  | stop {i a} {r : R} : r i = 0 → Exec k x (.loop i a) r r []
  | step {i a} {r : R} {s u t w} : r i ≠ 0 → Exec k x a r s t →
      Exec k x (.loop i a) s u w → Exec k x (.loop i a) r u (t ++ w)
  | left {a b r s t} : Exec k x a r s t → Exec k x (.pick a b) r s t
  | right {a b r s t} : Exec k x b r s t → Exec k x (.pick a b) r s t

def Accept (c : Code) (k : ℕ) {n : ℕ} (x : Tape n) (t : List (Fin n)) : Prop :=
  ∃ s, Exec k x c (init n) s t ∧ s 1 ≠ 0

end FirstBatch.VI.Counter
