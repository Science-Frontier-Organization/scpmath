import FirstBatch.VI.DetPatch

/-!
# VI, Remark 6.9(1)

Determinism restricts the actual program used to satisfy the budget.
A deterministic decider for the same language with unrelated traces
would be insufficient. All budget changes here are proved directly
from the exact trace compiler and the read-once finite patch.
-/

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k l : Nat → Nat} {f g : Language} {N : Nat} {P : Program}

/-- Stronger than length patching alone. An eventual budget change can
be carried out in the same pass. The number of guesses is unchanged. -/
theorem patch_limited (b : P.family.Limited k)
    (agree : ∀ n, N ≤ n → ∀ x, P.language n x ↔ g n x)
    (step : ∀ n, N ≤ n → k n ≤ l n) :
    ∃ A : Program, A.guesses = P.guesses ∧ A.family.Limited l ∧ A.language = g := by
  obtain ⟨A,_,d,small,big⟩ := patch_once P N g
  have eq : A.language = g := by
    funext n x
    apply propext
    rw [Success.language]
    rcases Nat.lt_or_ge n N with hn|hn
    · exact ⟨fun ⟨w,h⟩ => ((small x w hn).mp h).1,
        fun h => ⟨_,(small x _ hn).mpr ⟨h,rfl⟩⟩⟩
    · rw [← agree n hn x,Success.language]
      exact exists_congr (fun w => big x w hn)
  refine ⟨A,d,?_,eq⟩
  intro n x h
  have hx : g n x := eq ▸ (show A.language n x from h)
  rcases Nat.lt_or_ge n N with hn|hn
  · exact ⟨_,(small x _ hn).mpr ⟨hx,rfl⟩,
      Nat.le_trans (Nat.le_of_eq ((zero_cost _).mpr (List.nodup_finRange n))) (Nat.zero_le _)⟩
  · obtain ⟨w,hw,c⟩ := b n x ((agree n hn x).mpr hx)
    exact ⟨w,(big x w hn).mpr hw,Nat.le_trans c (step n hn)⟩

/-- The unrestricted version of Lemma 4.7 also follows with no
constant-overhead argument. -/
theorem patch_budget_once (e : TailEq f g) (h : Limited k f) : Limited k g := by
  obtain ⟨P,b,rfl⟩ := h
  obtain ⟨N,h⟩ := e
  obtain ⟨A,_,a,j⟩ := patch_limited b h (fun _ _ => Nat.le_refl _)
  exact ⟨A,a,j⟩

def D (k : Nat → Nat) : ClassOf := fun f =>
  ∃ P : Program, P.guesses = 0 ∧ P.family.Limited k ∧ P.language = f

namespace D

theorem subset (h : D k f) : Limited k f := by
  obtain ⟨P,_,b,e⟩ := h
  exact ⟨P,b,e⟩

theorem in_L (h : D k f) : L f := by
  obtain ⟨P,d,_,e⟩ := h
  exact ⟨P,d,e⟩

theorem full : D id = L := by
  funext f
  apply propext
  refine ⟨in_L,?_⟩
  rintro ⟨P,d,rfl⟩
  refine ⟨P,d,?_,rfl⟩
  rintro n x ⟨w,h⟩
  exact ⟨w,h,total_cost w⟩

theorem unique_trace (d : P.guesses = 0) {n} {x : Tape n} {w z}
    (a : Success P x w) (b : Success P x z) : w = z := by
  change (P.system n).Run x (.inl (P.start n)) w at a
  change (P.system n).Run x (.inl (P.start n)) z at b
  rw [P.exact_trace] at a b
  exact P.deterministic d x a b

theorem all_traces (d : P.guesses = 0) (b : P.family.Limited k) {n} {x : Tape n} {w}
    (a : Success P x w) : cost w ≤ k n := by
  obtain ⟨z,hz,h⟩ := b n x ⟨w,a⟩
  exact unique_trace d hz a ▸ h

/-- Simultaneous finite language patch and eventual budget inclusion. -/
theorem transfer (h : D k f) (e : ∀ n, N ≤ n → ∀ x, f n x ↔ g n x)
    (u : ∀ n, N ≤ n → k n ≤ l n) : D l g := by
  obtain ⟨P,d,b,rfl⟩ := h
  obtain ⟨A,v,a,j⟩ := patch_limited b e u
  exact ⟨A,v.trans d,a,j⟩

theorem patch (e : TailEq f g) (h : D k f) : D k g := by
  obtain ⟨N,e⟩ := e
  exact transfer h e (fun _ _ => Nat.le_refl _)

theorem lemma47 (e : TailEq f g) : D k f ↔ D k g := ⟨patch e,patch e.symm⟩

theorem eventually_mono (e : ∃ N, ∀ n, N ≤ n → k n ≤ l n) : Phase7B.Sub (D k) (D l) := by
  obtain ⟨N,e⟩ := e
  exact fun _ h => transfer h (fun _ _ _ => Iff.rfl) e

theorem mono (e : ∀ n, k n ≤ l n) : Phase7B.Sub (D k) (D l) :=
  eventually_mono ⟨0,fun n _ => e n⟩

theorem simulate {K : Nat → Nat} (h : LogMap K) (d : D k f) :
    D (fun n => k (K n)) (changed K f) := by
  obtain ⟨P,a,b,rfl⟩ := d
  obtain ⟨A,j,v,w⟩ := theorem45 h P
  exact ⟨A,v a,w k b,j⟩

end D

#print axioms patch_limited
#print axioms D.eventually_mono
#print axioms D.simulate
end FirstBatch.VI
