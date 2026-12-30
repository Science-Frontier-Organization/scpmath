import FirstBatch.VI.ClockTraceSpace
import FirstBatch.VI.ClockTraceReject
import FirstBatch.VI.SweepTable

/-!
# VI, Remark 3.3. No input query is added by the step clock

This construction keeps the given finite table and adjoins one private
binary track with its own head. It complements the compilation back to
the archival two-track format in `Sweep.totalize`. The prefix claims
below concern this explicit synchronized implementation.

`machine` delegates exactly the valid transitions of the given table.
`checked` uses the selector convention in which an incorrect predicted
answer can make one final read before rejection. The two conventions
have identical successful traces. Prefixes are compared separately
within each convention.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase6B.Shift Phase6B.Segments Phase6B.Eight
open Halt

variable {A : Machine} {n w k : ℕ} {x : Tape n} {p q r : A.Config n}
  {t u : List (Fin n)}

theorem single_move (det : Sweep.Deterministic A)
    (e : A.move x p q t) (f : A.move x p r u) : q = r ∧ t = u := by
  obtain ⟨a,⟨_,s,ms,hs,vs,es,rfl⟩,x₁⟩ := e
  obtain ⟨b,⟨_,z,mz,hz,vz,ez,rfl⟩,x₂⟩ := f
  obtain ⟨g,j⟩ := det s ms z mz (hs.trans hz.symm) (vs.trans vz.symm)
  rw [es,ez] at g
  have same : a = b ∧ t = u := by
    cases a <;> cases b
    · exact ⟨rfl,Eq.trans x₁ (Eq.symm x₂)⟩
    · contradiction
    · contradiction
    · exact ⟨congrArg some (x₁.1.symm.trans x₂.1),x₁.2.trans x₂.2.symm⟩
  cases j (es.trans (same.1.trans ez.symm))
  exact ⟨rfl,same.2⟩

theorem table_edge (e : edge (A.system n) x p q t) : A.move x p q t := by
  rcases e with ⟨k,rfl⟩|⟨_,g,rfl⟩
  · exact Machine.internal_move k
  · exact Machine.query_move g

variable (A : Machine) (n : ℕ)

abbrev Frame := A.Config n × Clock (width A n)
abbrev TrialFrame := Option (A.Config n) × Clock (width A n)

def machine : System n (Frame A n) := wrap (positive A n) (A.system n)
def checked : System n (TrialFrame A n) := wrap (positive A n) (trials A n)

theorem deterministic (d : Sweep.Deterministic A) (x : Tape n) :
    Single (machine A n) x :=
  single (fun _ _ _ _ _ g e => single_move d (table_edge g) (table_edge e))

theorem all_prefixes (x : Tape n) (q : A.Config n) (t : List (Fin n)) :
    (∃ c j, Prefix (machine A n) x (machine A n).initial (q,c) t j) ↔
    ∃ k ≤ 2^width A n, Prefix (A.system n) x (A.start n) q t k :=
  prefixes (positive A n) (A.system n) x (A.start n) q t

theorem checked_prefixes (x : Tape n) (z : Option (A.Config n)) (t : List (Fin n)) :
    (∃ c j, Prefix (checked A n) x (checked A n).initial (z,c) t j) ↔
    ∃ k ≤ 2^width A n, Prefix (trials A n) x (some (A.start n)) z t k :=
  prefixes (positive A n) (trials A n) x (some (A.start n)) z t

/-- A guessed query followed by rejection is not dropped from the trace.
Every comparison here is with exactly the selector convention above. -/
theorem rejecting_prefixes (x : Tape n) (t : List (Fin n)) :
    (∃ c j, Prefix (checked A n) x (checked A n).initial (none,c) t j) ↔
    ∃ k ≤ 2^width A n, Attempts A x (A.code n (A.start n)) 2 t k := by
  rw [checked_prefixes]
  constructor
  · rintro ⟨k,l,p⟩
    exact ⟨k,l,prefix_attempts p⟩
  · rintro ⟨k,l,p⟩
    obtain ⟨z,h,e⟩ := attempts_prefix p (some (A.start n)) rfl
    cases (output_reject z).mp e
    exact ⟨k,l,h⟩

def stepExponent := 4*(Footprint.coefficient A+1)+1

theorem halts {S : Type} (M : System n S) (x : Tape n) :
    let T := wrap (positive A n) M
    Acc (Below T x) T.initial ∧ Height T x T.initial ((n+2)^stepExponent A) := by
  refine ⟨all_halt _ _ _,?_⟩
  intro _ _ _ y
  have h := height (positive A n) M x M.initial (Nat.two_pow_pos _) y
  exact h.trans (polynomial_steps A n)

theorem timed_run (x : Tape n) (t : List (Fin n)) :
    ((machine A n).Run x (machine A n).initial t → (A.system n).Run x (A.start n) t) ∧
    ((A.system n).Run x (A.start n) t →
      ∃ u, (machine A n).Run x (machine A n).initial u ∧ u.Sublist t ∧ cost u ≤ cost t) :=
  ⟨fun e => project_run e,reduce_run _ (A.pool n) (A.complete n) (fits_old A n)⟩

theorem checked_run (x : Tape n) (t : List (Fin n)) :
    ((checked A n).Run x (checked A n).initial t → (A.system n).Run x (A.start n) t) ∧
    ((A.system n).Run x (A.start n) t →
      ∃ u, (checked A n).Run x (checked A n).initial u ∧ u.Sublist t ∧ cost u ≤ cost t) :=
  ⟨fun e => trials_run.mp (project_run e),fun e =>
    reduce_run _ (liftPool (A.pool n)) (pool_mem (A.complete n)) (fits A n) (trial_live e)⟩

/-- Explicit finite state enumerations for the graph interface. They are
not consulted by the clock or the original machine. -/
noncomputable def catalogue {S : Type} (f : S → Bits w) (hf : Function.Injective f) :
    List S :=
  letI := Fintype.ofInjective f hf
  Finset.univ.toList

theorem complete {S : Type} (f : S → Bits w) (hf : Function.Injective f) (s : S) :
    s ∈ catalogue f hf := by
  letI := Fintype.ofInjective f hf
  simp [catalogue]

theorem catalogue_bound {S : Type} (f : S → Bits w) (hf : Function.Injective f) :
    (catalogue f hf).length ≤ 2^w := by
  letI := Fintype.ofInjective f hf
  simpa [catalogue,Bits,Fintype.card_fun] using Fintype.card_le_of_injective f hf

noncomputable def family (A : Machine) : Family where
  State := Frame A
  system := machine A
  states n := catalogue _ (pack_injective A n)
  complete n := complete _ (pack_injective A n)
  small := ⟨constant A,fun n => (catalogue_bound _ (pack_injective A n)).trans
    (Footprint.pow_bound (space_old A n))⟩

noncomputable def checkedFamily (A : Machine) : Family where
  State := TrialFrame A
  system := checked A
  states n := catalogue _ (packReject_injective A n)
  complete n := complete _ (packReject_injective A n)
  small := ⟨constant A,fun n => (catalogue_bound _ (packReject_injective A n)).trans
    (Footprint.pow_bound (space A n))⟩

theorem preserve {B : Family}
    (g : ∀ n (x : Tape n) t,
      ((B.system n).Run x (B.system n).initial t → (A.system n).Run x (A.start n) t) ∧
      ((A.system n).Run x (A.start n) t →
        ∃ u, (B.system n).Run x (B.system n).initial u ∧ u.Sublist t ∧ cost u ≤ cost t)) :
    B.language = A.family.language ∧ ∀ K, B.Limited K ↔ A.family.Limited K := by
  have eq : B.language = A.family.language := by
    funext n x
    apply propext
    constructor
    · rintro ⟨t,e⟩
      exact ⟨t,(g n x t).1 e⟩
    · rintro ⟨t,e⟩
      obtain ⟨u,r,_⟩ := (g n x t).2 e
      exact ⟨u,r⟩
  refine ⟨eq,fun K => ⟨?_,?_⟩⟩
  · intro b n x a
    have e : B.language n x := eq.symm ▸ (show A.family.language n x from a)
    obtain ⟨t,r,l⟩ := b n x e
    exact ⟨t,(g n x t).1 r,l⟩
  · intro b n x a
    have e : A.family.language n x := eq ▸ (show B.language n x from a)
    obtain ⟨t,r,l⟩ := b n x e
    obtain ⟨u,y,_,j⟩ := (g n x t).2 r
    exact ⟨u,y,j.trans l⟩

theorem languages :
    (family A).language = A.family.language ∧
    ∀ K, (family A).Limited K ↔ A.family.Limited K :=
  preserve A (timed_run A)

theorem checked_languages :
    (checkedFamily A).language = A.family.language ∧
    ∀ K, (checkedFamily A).Limited K ↔ A.family.Limited K :=
  preserve A (checked_run A)

theorem checked_lift {v : Frame A n} (x : Tape n) (t : List (Fin n))
    (e : (machine A n).Run x v t) :
    (checked A n).Run x (some v.1,v.2) t := by
  induction e with
  | done f => exact .done ⟨f.1,f.2⟩
  | @silent p q t g _ ih =>
    refine .silent (b:=(some q.1,q.2)) ?_ ih
    rcases g with ⟨j,r,y⟩|⟨j,r⟩
    · exact .inl ⟨j,r,y⟩
    · exact .inr ⟨j,congrArg some r⟩
  | @probe p q t i g _ ih =>
    exact .probe (b:=(some q.1,q.2)) (i:=i) ⟨g.1,g.2.1,g.2.2⟩ ih

theorem checked_drop {v : TrialFrame A n} (x : Tape n) (t : List (Fin n))
    (e : (checked A n).Run x v t) :
    ∃ p, v.1 = some p ∧ (machine A n).Run x (p,v.2) t := by
  induction e with
  | @done v f =>
    rcases v with ⟨_|p,c⟩
    · exact False.elim f.2
    · exact ⟨p,rfl,.done ⟨f.1,f.2⟩⟩
  | @silent v z t g _ ih =>
    rcases v with ⟨_|p,c⟩ <;> rcases z with ⟨s,d⟩ <;>
      obtain ⟨q,he,y⟩ := ih <;> change s = some q at he <;> subst s
    · rcases g with ⟨_,e,_⟩|⟨_,e⟩
      · exact False.elim e
      · contradiction
    · refine ⟨p,rfl,.silent (b:=(q,d)) ?_ y⟩
      rcases g with ⟨j,r,k⟩|⟨j,r⟩
      · exact .inl ⟨j,r,k⟩
      · exact .inr ⟨j,Option.some.inj r⟩
  | @probe v z t i g _ ih =>
    rcases v with ⟨_|p,c⟩ <;> rcases z with ⟨s,d⟩ <;>
      obtain ⟨q,he,y⟩ := ih <;> change s = some q at he <;> subst s
    · exact False.elim g.2.1
    · exact ⟨p,rfl,.probe (b:=(q,d)) (i:=i) ⟨g.1,g.2.1,g.2.2⟩ y⟩

theorem checked_iff (x : Tape n) (t : List (Fin n)) :
    (checked A n).Run x (checked A n).initial t ↔
      (machine A n).Run x (machine A n).initial t := by
  refine ⟨fun e => ?_,checked_lift A n x t⟩
  obtain ⟨p,h,g⟩ := checked_drop A n x t e
  change some (A.start n) = some p at h
  cases Option.some.inj h
  exact g

/-- Uniform constants and the synchronized prefix and acceptance results
for the given table. No bound, trace or accepting continuation is supplied
to its transition function. -/
theorem remark33 :
    (family A).language = A.family.language ∧
    (∀ K, (family A).Limited K ↔ A.family.Limited K) ∧
    ∃ c d : ℕ, ∀ m,
      Function.Injective (pack A m) ∧
      (total A m:ℝ) ≤ c * Real.logb 2 ((m:ℝ)+2) ∧
      ∀ x : Tape m, let T := machine A m
        Acc (Below T x) T.initial ∧ Height T x T.initial ((m+2)^d) ∧
        (Sweep.Deterministic A → Single T x) ∧
        (∀ q t, (∃ b j, Prefix T x T.initial (q,b) t j) ↔
          ∃ k ≤ 2^width A m, Prefix (A.system m) x (A.start m) q t k) ∧
        ∀ t, (T.Run x T.initial t → (A.system m).Run x (A.start m) t) ∧
          ((A.system m).Run x (A.start m) t →
            ∃ u, T.Run x T.initial u ∧ u.Sublist t ∧ cost u ≤ cost t) := by
  obtain ⟨g,b⟩ := languages A
  refine ⟨g,b,constant A,stepExponent A,fun m =>
    ⟨pack_injective A m,space_old A m,fun x => ?_⟩⟩
  obtain ⟨h,j⟩ := halts A m (A.system m) x
  exact ⟨h,j,fun d => deterministic A m d x,all_prefixes A m x,timed_run A m x⟩

theorem remark33_checked :
    (checkedFamily A).language = A.family.language ∧
    (∀ K, (checkedFamily A).Limited K ↔ A.family.Limited K) ∧
    ∃ c d : ℕ, ∀ m,
      Function.Injective (packReject A m) ∧
      ((1+total A m:ℕ):ℝ) ≤ c * Real.logb 2 ((m:ℝ)+2) ∧
      ∀ x : Tape m, let T := checked A m
        Acc (Below T x) T.initial ∧ Height T x T.initial ((m+2)^d) ∧
        (∀ q t, (∃ b j, Prefix T x T.initial (q,b) t j) ↔
          ∃ k ≤ 2^width A m, Prefix (trials A m) x (some (A.start m)) q t k) ∧
        (∀ t, (∃ b j, Prefix T x T.initial (none,b) t j) ↔
          ∃ k ≤ 2^width A m, Attempts A x (A.code m (A.start m)) 2 t k) ∧
        ∀ t, T.Run x T.initial t ↔ (machine A m).Run x (machine A m).initial t := by
  obtain ⟨g,b⟩ := checked_languages A
  refine ⟨g,b,constant A,stepExponent A,fun m =>
    ⟨packReject_injective A m,space A m,fun x => ?_⟩⟩
  obtain ⟨h,j⟩ := halts A m (trials A m) x
  exact ⟨h,j,checked_prefixes A m x,rejecting_prefixes A m x,checked_iff A m x⟩

#print axioms remark33
#print axioms remark33_checked

end FirstBatch.VI.ClockTrace
