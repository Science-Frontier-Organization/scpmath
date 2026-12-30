import FirstBatch.VI.TwoWayEquivalence
import FirstBatch.VI.UnaryCompile
import FirstBatch.VI.SweepLength

/-!
# The unary-input formulation of length computability (VI, p. 9)

The unary machine receives no length bits. The only input symbols before
its right marker are ones. The output in either model is read as an
unsigned binary number, with padding by leading zeros allowed.
-/
namespace FirstBatch.VI.Textbook
open Phase7B Phase7B.Uniform Phase7B.TapeMachine
open Phase6B.Shift

def UnaryMap (K : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.NoLength ∧ M.Det ∧
    ∀ n, M.Outputs n (M.init n) (K n)

namespace Shuttle

variable {A : Machine} {n v : ℕ}

theorem before {p q : S A n}
    (h : Relation.ReflTransGen ((table A).Step (unary n)) p q)
    (g : (table A).Outputs n q v) : (table A).Outputs n p v := by
  induction h with
  | refl => exact g
  | tail _ e ih => exact ih (.step e g)

theorem prints {q : A.Config n} (h : Sweep.Outputs A n q v) (d : Bits (A.W n)) :
    (table A).Outputs n (base q d .entry) v := by
  induction h generalizing d with
  | done a => exact .done ⟨a,rfl⟩
  | @step q r _ a _ ih =>
    refine before (deliver (unary n) q d a.1).path ?_
    have g : A.move (unary n) q r [] := ⟨none,a,rfl⟩
    have z := (issue (x:=unary n) q a.1 _).mpr ⟨r,[],g,rfl⟩
    exact .step z (ih (Sweep.bin _ n))

end Shuttle

theorem unary_iff {K : ℕ → ℕ} : UnaryMap K ↔ Sweep.TapeMap K := by
  constructor
  · rintro ⟨Q,i,M,_,hd,h⟩
    letI := i
    exact Sweep.length_iff.mp (TM.outputs_logMap hd h)
  · rintro ⟨A,hd,_,h⟩
    refine ⟨Shuttle.Ctrl A,Shuttle.ctrl_finite A,Shuttle.table A,Shuttle.blind A,
      Shuttle.deterministic hd,fun n => ?_⟩
    exact Shuttle.prints (h n) (fun _ => false)

theorem length_iff {K : ℕ → ℕ} : LogMap K ↔ UnaryMap K :=
  Sweep.length_iff.trans unary_iff.symm

#print axioms unary_iff
#print axioms length_iff

end FirstBatch.VI.Textbook
