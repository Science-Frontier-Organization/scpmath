import FirstBatch.VI.SweepLength
import FirstBatch.VI.Deterministic
import CacheExact

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Identities for the *actual rule tables*. In particular, part (1)
of Theorem 4.5 uses the same simulator for all budget functions. -/

def TapeD (k : ℕ → ℕ) : ClassOf := fun f =>
  ∃ A : Machine, Deterministic A ∧ A.family.Limited k ∧ A.family.language = f

abbrev Accepted (A : Machine) {n} (x : Tape n) (t : List (Fin n)) :=
  (A.system n).Run x (A.start n) t

theorem tape_D (k : ℕ → ℕ) : TapeD k = D k := by
  funext f
  apply propext
  constructor
  · rintro ⟨A,d,b,rfl⟩
    obtain ⟨P,z,_,e,h⟩ := DetTape.simulate d
    refine ⟨P,z,?_,e⟩
    intro n x a
    obtain ⟨t,w,c⟩ := b n x (show A.family.language n x from e ▸ (show P.language n x from a))
    exact ⟨t,(h n x t).mp w,c⟩
  · rintro ⟨P,z,b,rfl⟩
    obtain ⟨A,d,e,h⟩ := reverse_compiler P
    refine ⟨A,d z,?_,e⟩
    intro n x a
    obtain ⟨t,w,c⟩ := b n x (show P.language n x from e ▸ (show A.family.language n x from a))
    exact ⟨t,(h n x t).mpr w,c⟩

theorem lemma41 (A : Machine) :
    ∃ B : Machine, ∀ n (x : Tape n) t, Accepted B x t ↔
      ∃ i r, i ≤ n ∧ Accepted A x r ∧ t = saved i r := by
  obtain ⟨P,_,_,a⟩ := A.simulate
  obtain ⟨R,_,b⟩ := memoize P
  obtain ⟨B,_,_,c⟩ := reverse_compiler R
  refine ⟨B,fun n x t => ?_⟩
  rw [Accepted,c,b]
  exact exists_congr fun _ => exists_congr fun r => and_congr_right' (and_congr_left' (a n x r).symm)

theorem theorem42 (k : ℕ → ℕ) (c : ℕ) :
    TapeMachine.Class (fun n => k n + c) = TapeMachine.Class k := by
  rw [tape_class,tape_class,add_constant]

theorem represent (A : Machine) :
    ∃ P : Program, (Deterministic A → P.guesses = 0) ∧
      ∀ n (x : Tape n) t, Accepted A x t ↔ Success P x t := by
  by_cases d : Deterministic A
  · obtain ⟨P,z,_,_,v⟩ := DetTape.simulate d
    exact ⟨P,fun _ => z,v⟩
  · obtain ⟨P,_,_,v⟩ := A.simulate
    exact ⟨P,fun e => False.elim (d e),v⟩

theorem exact_simulation {K} (hk : TapeMap K) (A : Machine) :
    ∃ B : Machine, (Deterministic A → Deterministic B) ∧
      ∀ n (x : Tape n) w, Accepted B x w ↔
        ∃ t, Accepted A (window (K n) x) t ∧ w = retape n t := by
  obtain ⟨P,d,h⟩ := represent A
  obtain ⟨R,_,z,m⟩ := Sim.simulate hk.logMap P
  obtain ⟨B,det,_,b⟩ := reverse_compiler R
  refine ⟨B,fun a => det (z (d a)),fun n x w => ?_⟩
  rw [Accepted,b,m]
  exact exists_congr fun t => and_congr_left' (h _ _ t).symm

theorem sharp_simulation {K} (hk : TapeMap K) (A : Machine) :
    ∃ B : Machine, (Deterministic A → Deterministic B) ∧
      B.family.language = changed K A.family.language ∧
      ∀ k, A.family.Limited k →
        B.family.Limited (fun n => min (k (K n)) (min (K n) n)) := by
  obtain ⟨B,d,e⟩ := exact_simulation hk A
  have eq : B.family.language = changed K A.family.language := by
    funext n x
    apply propext
    constructor
    · rintro ⟨w,b⟩
      obtain ⟨t,c,_⟩ := (e n x w).mp b
      exact ⟨t,c⟩
    · rintro ⟨t,c⟩
      exact ⟨_,(e n x _).mpr ⟨t,c,rfl⟩⟩
  refine ⟨B,d,eq,?_⟩
  intro k b n x a
  change B.family.language n x at a
  rw [eq] at a
  obtain ⟨t,ht,g⟩ := b (K n) (window (K n) x) a
  exact ⟨_,(e n x _).mpr ⟨t,ht,rfl⟩,
    le_min ((retape_cost n _).trans g)
      (le_min ((retape_cost n _).trans (total_cost _)) (total_cost _))⟩

theorem sharp_budget {K f k} (hk : LogMap K) (h : Limited k f) :
    Limited (fun n => min (k (K n)) (min (K n) n)) (changed K f) := by
  rw [← tape_class] at h ⊢
  obtain ⟨A,rfl,b⟩ := h
  obtain ⟨B,_,e,c⟩ := sharp_simulation (length_iff.mp hk) A
  exact ⟨B,e,c k b⟩

#print axioms tape_D
#print axioms lemma41
#print axioms theorem42
#print axioms exact_simulation
#print axioms sharp_budget
end FirstBatch.VI.Sweep
