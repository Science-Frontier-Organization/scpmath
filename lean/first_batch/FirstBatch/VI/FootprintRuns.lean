import FirstBatch.VI.FootprintSupport

/-!
# Definitions 3.1 and 3.2 with explicit finite computations

A computation is a list of entries from the fixed table. The current state
and the next rule determine whether an address is recorded. No trace or
budget enters the validity check of a step.
-/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

variable (A : Machine)

/-- On an out-of-bounds query only a rule for the answer zero may fire. -/
def response (x : Tape n) (q : A.Config n) (r : Rule A.controls) : Prop :=
  match r.answer with
  | none => True
  | some v =>
    if h : addressOf q.2.2.2 < n then v = x ⟨_,h⟩ else v = false

def enabled (x : Tape n) (q : A.Config n) (r : Rule A.controls) : Prop :=
  ¬ A.accepts n q ∧ r ∈ A.rules ∧ r.source = q.1 ∧ r.see = A.view n q ∧
    response A x q r

/-- Every in-range query contributes one occurrence, even when the
destination and writes happen to be identical for both possible answers. -/
def record (q : A.Config n) (r : Rule A.controls) : List (Fin n) :=
  match r.answer with
  | none => []
  | some _ => if h : addressOf q.2.2.2 < n then [⟨_,h⟩] else []

def trace : A.Config n → List (Rule A.controls) → List (Fin n)
  | _, [] => []
  | q, r::π => record A q r ++ trace (A.applyRule n q r) π

def valid (x : Tape n) : A.Config n → List (Rule A.controls) → Prop
  | q, [] => A.accepts n q
  | q, r::π => enabled A x q r ∧ valid x (A.applyRule n q r) π

theorem valid_run (x : Tape n) {q : A.Config n} {π : List (Rule A.controls)}
    (h : valid A x q π) :
    (A.system n).Run x q (trace A q π) := by
  induction π generalizing q with
  | nil => exact .done h
  | cons r π ih =>
    obtain ⟨⟨hn,hr,hs,hv,ha⟩,ht⟩ := h
    have step : A.goes n q r.answer (A.applyRule n q r) :=
      ⟨hn,r,hr,hs,hv,rfl,rfl⟩
    have tail := ih ht
    rw [trace,record]
    unfold response at ha
    cases he : r.answer with
    | none =>
      rw [he] at step
      exact .silent (Or.inl step) tail
    | some b =>
      rw [he] at step ha
      by_cases hi : addressOf q.2.2.2 < n
      · simp only [dif_pos hi] at ha ⊢
        rw [ha] at step
        exact .probe (i := ⟨_,hi⟩) ⟨rfl,step⟩ tail
      · simp only [dif_neg hi] at ha ⊢
        rw [ha] at step
        exact .silent (Or.inr ⟨Nat.le_of_not_gt hi,step⟩) tail

theorem run_valid (x : Tape n) {q : A.Config n} {t : List (Fin n)}
    (h : (A.system n).Run x q t) :
    ∃ π, valid A x q π ∧ trace A q π = t := by
  induction h with
  | done h => exact ⟨[],h,rfl⟩
  | @silent q v t h _ ih =>
    obtain ⟨π,hπ,e⟩ := ih
    rcases h with h | ⟨ho,h⟩
    · obtain ⟨hn,r,hr,hs,hv,ha,he⟩ := h
      subst v
      refine ⟨r::π,⟨⟨hn,hr,hs,hv,?_⟩,hπ⟩,?_⟩
      · simp [response,ha]
      · simp [trace,record,ha,e]
    · obtain ⟨hn,r,hr,hs,hv,ha,he⟩ := h
      subst v
      refine ⟨r::π,⟨⟨hn,hr,hs,hv,?_⟩,hπ⟩,?_⟩
      · simp [response,ha,Nat.not_lt.mpr ho]
      · simp [trace,record,ha,Nat.not_lt.mpr ho,e]
  | @probe q v t i h _ ih =>
    obtain ⟨π,hπ,e⟩ := ih
    obtain ⟨hidx,hn,r,hr,hs,hv,ha,he⟩ := h
    subst v
    have hi : addressOf q.2.2.2 < n := hidx.trans_lt i.isLt
    have eq : (⟨_,hi⟩ : Fin n) = i := Fin.ext hidx
    refine ⟨r::π,⟨⟨hn,hr,hs,hv,?_⟩,hπ⟩,?_⟩
    · simp only [response,ha,dif_pos hi,eq]
    · simp [trace,record,ha,hi,eq,e]

def acc (x : Tape n) (π : List (Rule A.controls)) := valid A x (A.start n) π

def queries (n : ℕ) (π : List (Rule A.controls)) := trace A (A.start n) π

theorem acc_iff (x : Tape n) (t : List (Fin n)) :
    (∃ π, acc A x π ∧ queries A n π = t) ↔ accepting A x t := by
  constructor
  · rintro ⟨π,h,rfl⟩
    exact valid_run A x h
  · exact run_valid A x

def Clauses (K : ℕ → ℕ) (F : Language) : Prop :=
  ∀ n (x : Tape n),
    (F n x ↔ ∃ π, acc A x π) ∧
    (F n x → ∃ π, acc A x π ∧ (rereads (queries A n π)).card ≤ K n)

theorem clauses_iff (K : ℕ → ℕ) (F : Language) :
    Clauses A K F ↔ Recognizes A K F := by
  constructor
  · intro h n x
    refine ⟨(h n x).1.trans ⟨?_,?_⟩,?_⟩
    · rintro ⟨π,hπ⟩
      exact ⟨_,(acc_iff A x _).mp ⟨π,hπ,rfl⟩⟩
    · rintro ⟨t,ht⟩
      obtain ⟨π,hπ,_⟩ := (acc_iff A x t).mpr ht
      exact ⟨π,hπ⟩
    · intro hx
      obtain ⟨π,hπ,hk⟩ := (h n x).2 hx
      exact ⟨_,(acc_iff A x _).mp ⟨π,hπ,rfl⟩,hk⟩
  · intro h n x
    refine ⟨(h n x).1.trans ⟨?_,?_⟩,?_⟩
    · rintro ⟨t,ht⟩
      obtain ⟨π,hπ,_⟩ := (acc_iff A x t).mpr ht
      exact ⟨π,hπ⟩
    · rintro ⟨π,hπ⟩
      exact ⟨_,(acc_iff A x _).mp ⟨π,hπ,rfl⟩⟩
    · intro hx
      obtain ⟨t,ht,hk⟩ := (h n x).2 hx
      obtain ⟨π,hπ,rfl⟩ := (acc_iff A x t).mpr ht
      exact ⟨π,hπ,hk⟩

theorem class_iff (K : ℕ → ℕ) (F : Language) :
    TapeMachine.Class K F ↔ ∃ A : Machine, Clauses A K F :=
  (definition32 K F).trans (exists_congr fun B => (clauses_iff B K F).symm)

end FirstBatch.VI.Footprint
