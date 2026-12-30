import FirstBatch.VI.ClockTraceScan
import FirstBatch.VI.HaltSimple

/-!
# Synchronizing a fixed transition system with the private clock

The work and address heads, writes and read actions are exactly those of
the underlying system on delegated steps. All other steps leave its
entire configuration unchanged. Prefixes have no final-state hypothesis.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase6B.Shift Halt

variable {S : Type} {n w k l a : ℕ} {h : 0 < w}
  {M : System n S} {x : Tape n} {u t : List (Fin n)} {p q r : S}
  {c d : Clock w}

/-- A finite prefix can stop at any state, including an immediate reject
or the middle of the clock's return pass. The last index counts all steps. -/
inductive Prefix (M : System n S) (x : Tape n) :
    S → S → List (Fin n) → ℕ → Prop
  | empty (p) : Prefix M x p p [] 0
  | step {p q r u t k} : edge M x p q u → Prefix M x q r t k →
      Prefix M x p r (u++t) (k+1)

theorem Prefix.run (e : Prefix M x p q t k) (a : M.final q) : M.Run x p t := by
  induction e with
  | empty => exact .done a
  | step e _ ih =>
    rcases e with ⟨e,rfl⟩ | ⟨i,e,rfl⟩
    · exact .silent e (ih a)
    · exact .probe e (ih a)

theorem run_prefix (e : M.Run x p t) :
    ∃ q k, Prefix M x p q t k ∧ M.final q := by
  induction e with
  | done f => exact ⟨_,_,.empty _,f⟩
  | silent s _ ih =>
    obtain ⟨q,k,y,a⟩ := ih
    exact ⟨q,_,.step (u:=[]) (.inl ⟨s,rfl⟩) y,a⟩
  | @probe _ _ _ i s _ ih =>
    obtain ⟨q,k,y,a⟩ := ih
    exact ⟨q,_,.step (u:=[i]) (.inr ⟨i,s,rfl⟩) y,a⟩

def wrap (h : 0 < w) (M : System n S) : System n (S × Clock w) where
  initial := (M.initial,home h 0)
  final p := p.2.mode = .ready ∧ M.final p.1
  internal p q :=
    (consult p.2 = .delegate ∧ M.internal p.1 q.1 ∧ q.2 = beginScan p.2) ∨
    (tick p.2 = some q.2 ∧ q.1 = p.1)
  query p i b q :=
    consult p.2 = .delegate ∧ M.query p.1 i b q.1 ∧ q.2 = beginScan p.2

theorem step_iff {v z : S × Clock w} :
    edge (wrap h M) x v z u ↔
    (v.2.mode = .ready ∧ edge M x v.1 z.1 u ∧ z.2 = beginScan v.2) ∨
    (tick v.2 = some z.2 ∧ z.1 = v.1 ∧ u = []) := by
  constructor
  · rintro (⟨(⟨j,e,b⟩|⟨f,b⟩),rfl⟩|⟨i,⟨j,e,b⟩,rfl⟩)
    · exact .inl ⟨(delegates _).mp j,.inl ⟨e,rfl⟩,b⟩
    · exact .inr ⟨f,b,rfl⟩
    · exact .inl ⟨(delegates _).mp j,.inr ⟨i,e,rfl⟩,b⟩
  · rintro (⟨j,(⟨e,rfl⟩|⟨i,e,rfl⟩),b⟩|⟨f,b,rfl⟩)
    · exact .inl ⟨.inl ⟨(delegates _).mpr j,e,b⟩,rfl⟩
    · exact .inr ⟨i,⟨(delegates _).mpr j,e,b⟩,rfl⟩
    · exact .inl ⟨.inr ⟨f,b⟩,rfl⟩

/-- Erase only clock transitions. Every address and both endpoint
configurations are retained, with no need for an accepting continuation. -/
theorem project {v z : S × Clock w} (e : Prefix (wrap h M) x v z t k) :
    ∃ l ≤ k, Prefix M x v.1 z.1 t l := by
  induction e with
  | empty => exact ⟨_,le_rfl,.empty _⟩
  | step e _ ih =>
    obtain ⟨l,hl,y⟩ := ih
    rcases step_iff.mp e with ⟨_,move,_⟩|⟨_,b,rfl⟩
    · exact ⟨_,Nat.succ_le_succ hl,.step move y⟩
    · rw [b] at y
      exact ⟨_,Nat.le_succ_of_le hl,y⟩

theorem project_run {v : S × Clock w} (e : (wrap h M).Run x v t) : M.Run x v.1 t := by
  obtain ⟨_,_,path,final⟩ := run_prefix e
  obtain ⟨_,_,p⟩ := project path
  exact p.run final.2

/-- Rules on different branches can never be confused with timer edits. -/
def Single (M : System n S) (x : Tape n) : Prop :=
  ∀ ⦃p q r u t⦄, edge M x p q u → edge M x p r t → q = r ∧ u = t

theorem single (e : Single M x) : Single (wrap h M) x := by
  intro v z y u t g j
  rcases step_iff.mp g with ⟨a,f,d⟩|⟨a,f,rfl⟩ <;>
    rcases step_iff.mp j with ⟨b,k,i⟩|⟨b,k,rfl⟩
  · obtain ⟨s,t⟩ := e f k
    exact ⟨Prod.ext s (d.trans i.symm),t⟩
  · rw [ready_quiet a] at b
    contradiction
  · rw [ready_quiet b] at a
    contradiction
  · exact ⟨Prod.ext (f.trans k.symm) (Option.some.inj (a.symm.trans b)),rfl⟩

def Below (M : System n S) (x : Tape n) (q p : S) := ∃ u, edge M x p q u

def Height (M : System n S) (x : Tape n) (p : S) (k : ℕ) : Prop :=
  ∀ ⦃q u l⦄, Prefix M x p q u l → l ≤ k

theorem Height.acc (e : Height M x p k) : Acc (Below M x) p := by
  induction k generalizing p with
  | zero =>
    refine Acc.intro _ ?_
    rintro q ⟨u,h⟩
    exact False.elim (Nat.not_succ_le_zero 0 (e (.step h (.empty _))))
  | succ k ih =>
    refine Acc.intro _ ?_
    rintro q ⟨u,h⟩
    exact ih (fun _ _ _ z => Nat.le_of_succ_le_succ (e (.step h z)))

theorem pass_height {o : Option (Clock w)} (e : Pass c o l)
    (good : ∀ d, o = some d → Height (wrap h M) x (p,d) k) :
    Height (wrap h M) x (p,c) (k+l) := by
  induction e with
  | here => exact fun _ _ _ g => Nat.le_trans (good _ rfl g) (Nat.le_add_right _ _)
  | stop blocked stop =>
    intro q t j f
    cases f with
    | empty => exact Nat.zero_le _
    | step g _ =>
      rcases step_iff.mp g with ⟨a,_,_⟩|⟨a,_,_⟩
      · contradiction
      · rw [stop] at a
        contradiction
  | @step c d t l e _ ih =>
    intro q u j f
    cases f with
    | empty => exact Nat.zero_le _
    | @step _ z _ _ _ _ g f =>
      rcases step_iff.mp g with ⟨a,_,_⟩|⟨a,b,_⟩
      · rw [ready_quiet a] at e
        contradiction
      · have he : z = (p,d) := Prod.ext b (Option.some.inj (a.symm.trans e))
        subst z
        exact Nat.succ_le_succ (ih good f)

/-- The bound counts every physical step, including return passes. -/
theorem height (h : 0 < w) (M : System n S) (x : Tape n) (p : S) {a : ℕ} (ha : a < 2^w) :
    Height (wrap h M) x (p,home h a) ((2^w-a)*(2*w+1)) := by
  intro r t k y
  cases y with
  | empty => exact Nat.zero_le _
  | @step _ z _ u t l g y =>
    rcases step_iff.mp g with ⟨_,_,b⟩|⟨e,_,_⟩
    · let m := 2^w-(a+1)
      have e : z = (z.1,beginScan (home h a)) := Prod.ext rfl b
      rw [e] at y
      have bound : Height (wrap h M) x (z.1,beginScan (home h a))
          (m*(2*w+1)+2*w) := by
        apply pass_height (round h ha)
        intro d e
        rw [result] at e
        split at e
        next ha' =>
          cases Option.some.inj e
          exact height h M x _ ha'
        next => contradiction
      rw [show 2^w-a = m+1 by dsimp [m]; omega,Nat.succ_mul]
      exact Nat.succ_le_succ (bound y)
    · rw [ready_quiet (show (home h a).mode = .ready from rfl)] at e
      contradiction
termination_by 2^w-a
decreasing_by omega

theorem all_halt (h : 0 < w) (M : System n S) (x : Tape n) :
    Acc (Below (wrap h M) x) (wrap h M).initial :=
  (height h M x M.initial (Nat.two_pow_pos _)).acc

end FirstBatch.VI.ClockTrace
