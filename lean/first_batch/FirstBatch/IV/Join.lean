import FirstBatch.IV.Rounding
import FirstBatch.IV.MatchFine
import FirstBatch.IV.PointerBridge
import FirstBatch.IV.GridPath

/-! # Joint realization of the pointers and a homogeneous grid

There is a single finite law for a given horizon and cutoff. The complete
uniform pointer marginal and the complete fine-box product marginal are
both exact. The law is independent of the moment order.
-/

open Finset MeasureTheory
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n M : ℕ} {R : ℝ}

abbrev fineLaw (b n : ℕ) := law (mesh b n) (horizon b n)
abbrev fineSet (b n : ℕ) := window 0 (horizon b n * mesh b n)
abbrev index (b n : ℕ) := code b (mesh b n)
abbrev shortPart (b n : ℕ) (R : ℝ) := fineShort b n R (index b n)

lemma drop_law (hb : 0 < b) (n : ℕ) (R : ℝ) (f : Config → ℝ) :
    (fineLaw b n).avg (fun S => f ((shortPart b n R S).image (coarse (index b n)))) =
      (bits (occupiedProb ∘ area (rounded b (mesh b n))) (short b n R)).avg f := by
  let q := cellLaw (index b n) (horizon b n * mesh b n) (mesh b n)
  have hg := avg_project _ (code_mono b (mesh b n)) (horizon b n * mesh b n) (n+1)
    (mesh b n) (fun S => f (S ∩ short b n R))
  have he (S : Config) : (shortPart b n R S).image (coarse (index b n)) =
      project (index b n) (n+1) S ∩ short b n R := by
    rw [shortPart,fineShort_image,project,inter_assoc,inter_eq_right.mpr (short_subset _ _ _)]
  simp_rw [he]
  refine hg.trans ((avg_bits_restrict q (short_subset b n R) f).trans ?_)
  apply avg_bits_congr
  intro e he
  obtain ⟨h₁,h₂,_⟩ := mem_short.mp he
  simp only [q,cellLaw,index,code_width hb (mesh_length b n) (h₁.le.trans h₂),
    code_width hb (mesh_length b n) h₂,Function.comp_apply,area]

structure Joint (b : ℕ) where
  x : State b
  added : Config
  fine : Config

instance (b : ℕ) : MeasurableSpace (Joint b) := ⊤
instance (b : ℕ) : MeasurableSingletonClass (Joint b) := ⟨fun _ => trivial⟩

def Matched (n : ℕ) (R : ℝ) (z : Joint b) :=
  valid n R z.x ∧ z.added ⊆ short b n R ∧ z.fine ⊆ fineSet b n ∧
    fromSlots n R z.x ∪ z.added =
      (shortPart b n R z.fine).image (coarse (index b n))

structure Coupling (n : ℕ) (R : ℝ) (P : FiniteLaw (State b)) (Q : FiniteLaw (Joint b)) : Prop where
  slots : Coupled b n R P
  support : ∀ z ∈ Q.atoms, Matched n R z
  draw : ∀ f, Q.avg (fun z => f z.x) = P.avg f
  extra : ∀ f, Q.avg (fun z => f z.added) = (padding b n R).avg f
  grid : ∀ f, Q.avg (fun z => f z.fine) = (fineLaw b n).avg f

theorem coupling_exists (hb : 0 < b) (n : ℕ) (R : ℝ) :
    ∃ P : FiniteLaw (State b), ∃ Q, Coupling n R P Q := by
  obtain ⟨P,hP⟩ := exists_coupled b n R
  have he : FiniteLaw.SameLaw (P.pair (padding b n R))
      (fun z => fromSlots n R z.1 ∪ z.2)
      (fineLaw b n) (fun S => (shortPart b n R S).image (coarse (index b n))) :=
    fun f => (supplemented_law hP hb (rounded_lower b (mesh_pos b n)) f).trans
      (drop_law hb n R f).symm
  obtain ⟨T,ht,h₁,h₂⟩ := FiniteLaw.glue he
  let out (y : (State b × Config) × Config) : Joint b := ⟨y.1.1,y.1.2,y.2⟩
  refine ⟨P,T.push out,hP,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h₃,h₄,h₅⟩ := ht y hy
    obtain ⟨h₆,h₇⟩ := (FiniteLaw.mem_pair _ _).mp h₃
    exact ⟨hP.support _ h₆,(bits_atoms _).mp h₇,(bits_atoms _).mp h₄,h₅⟩
  · intro f
    rw [FiniteLaw.avg_push]
    exact (h₁ (fun z => f z.1)).trans (FiniteLaw.avg_pair_fst _ _ f)
  · intro f
    rw [FiniteLaw.avg_push]
    exact (h₁ (fun z => f z.2)).trans (FiniteLaw.avg_pair_snd _ _ f)
  · intro f
    rw [FiniteLaw.avg_push]
    exact h₂ f

variable {P : FiniteLaw (State b)} {Q : FiniteLaw (Joint b)}

lemma Coupling.pointer (h : Coupling n R P Q) (f : Sample b → ℝ)
    (hf : ∀ x y : Sample b, (∀ s ∈ FirstBatch.IV.slots b n, x s = y s) → f x = f y) :
    Q.avg (fun z => f (target z.x)) = ∫ ω, f ω ∂pointerLaw b :=
  (h.draw (fun x => f (target x))).trans (pointer_integral h.slots f hf)

lemma Coupling.discrete (h : Coupling n R P Q) (f : (ℕ → ℝ) → ℝ)
    (hf : ∀ x y : ℕ → ℝ, (∀ m ≤ n, x m = y m) → f x = f y) :
    Q.avg (fun z => f (L (path z.x))) = ∫ ω, f (L (history ω)) ∂pointerLaw b :=
  h.pointer (fun ω => f (L (history ω))) (fun _ _ he =>
    hf _ _ fun _ hm => L_congr_prefix he hm)

end
end FirstBatch.IV.ClockGrid
