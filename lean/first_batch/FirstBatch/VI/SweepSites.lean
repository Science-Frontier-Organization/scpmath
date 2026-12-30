import FirstBatch.VI.SweepStack
import Mathlib.Data.Set.Finite.Basic

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {σ : Type} {n w : ℕ} {x : Tape n} {p q r : State σ w}
  {t u : List (Fin n)} {a b : Cmd σ} {l k : List (Cmd σ)}

def sites : Cmd σ → List (Cmd σ) → List (List (Cmd σ))
  | .seq a b, k => (.seq a b :: k) :: (sites a (b::k) ++ sites b k)
  | .cond g a b, k => (.cond g a b :: k) :: (sites a k ++ sites b k)
  | .loop g a, k => (.loop g a :: k) :: sites a (.loop g a :: k)
  | .pick a b, k => (.pick a b :: k) :: (sites a k ++ sites b k)
  | c, k => [c :: k]

theorem site (a : Cmd σ) (l : List (Cmd σ)) : a::l ∈ sites a l := by
  cases a <;> simp [sites]

theorem follows {v ans s z e} {j : List (Cmd σ)}
    (start : l ∈ sites a k) (jump : Next s v l ans z j e) :
    j ∈ sites a k ∨ j = k := by
  induction a generalizing k l with
  | act | probe | fail =>
    simp only [sites,List.mem_singleton] at start
    subst l
    cases jump <;> exact Or.inr rfl
  | seq a b ih jh =>
    simp only [sites,List.mem_cons,List.mem_append] at start ⊢
    rcases start with rfl | m | m
    · cases jump
      exact .inl (.inr (.inl (site ..)))
    · rcases ih m jump with h|rfl
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (site ..)))
    · exact (jh m jump).imp_left fun h => .inr (.inr h)
  | cond _ a b ih jh | pick a b ih jh =>
    simp only [sites,List.mem_cons,List.mem_append] at start ⊢
    rcases start with rfl | m | m
    · cases jump
      · exact .inl (.inr (.inl (site ..)))
      · exact .inl (.inr (.inr (site ..)))
    · exact (ih m jump).imp_left fun h => .inr (.inl h)
    · exact (jh m jump).imp_left fun h => .inr (.inr h)
  | loop g a ih =>
    simp only [sites,List.mem_cons] at start ⊢
    rcases start with rfl | m
    · cases jump
      · exact .inr rfl
      · exact .inl (.inr (site ..))
    · exact .inl (ih m jump).symm

theorem det_site (h : a.det = true) (st : b::l ∈ sites a k) : b.det = true := by
  induction a generalizing k with
  | act | probe | fail => simp [sites] at st; simp [st,Cmd.det]
  | seq a c ih jh | cond _ a c ih jh =>
    simp only [sites,List.mem_cons,List.cons.injEq,List.mem_append] at st
    rcases st with ⟨rfl,_⟩ | z | z
    · exact h
    · exact ih (Bool.and_eq_true_iff.mp h).1 z
    · exact jh (Bool.and_eq_true_iff.mp h).2 z
  | loop g a ih =>
    simp only [sites,List.mem_cons,List.cons.injEq] at st
    rcases st with ⟨rfl,_⟩ | z
    · exact h
    · exact ih h z
  | pick => cases h

def PCs (a : Cmd σ) := {l | l ∈ [] :: sites a []}

theorem entry (a : Cmd σ) : [a] ∈ PCs a := List.mem_cons.mpr (.inr (site ..))
theorem exit (a : Cmd σ) : [] ∈ PCs a := List.Mem.head _
theorem finitePC (a : Cmd σ) : (PCs a).Finite := List.finite_toSet _

theorem pc_next {v ans s z e} (h : l ∈ PCs a) (j : Next s v l ans z k e) : k ∈ PCs a := by
  rcases List.mem_cons.mp h with rfl | h
  · cases j
  · exact List.mem_cons.mpr (follows h j).symm

/-- Instructions can wait for a Boolean reply or be silent, never both.
If they wait for a reply there is at most one successor for each bit. -/
theorem next_det {v i j s z y e f h} (d : a.det = true) (m : l ∈ PCs a)
    (r : Next s v l i z k e) (t : Next s v l j y h f) :
    i.isSome = j.isSome ∧ (i = j → z = y ∧ k = h ∧ e = f) := by
  cases l with
  | nil => cases r
  | cons c l =>
    have u := det_site d ((List.mem_cons.mp m).resolve_left (by simp))
    cases r <;> cases t <;> simp_all [Cmd.det]

#print axioms pc_next
#print axioms next_det
end FirstBatch.VI.Sweep
