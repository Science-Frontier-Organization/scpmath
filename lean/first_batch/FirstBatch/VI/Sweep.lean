import FirstBatch.VI.Counter
import TapeMachine

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! A structured finite control language for the two-track machine.
Only the current view can be inspected in a silent instruction. Scratch
space σ is finite in the table compiler. A probe leaves both tracks
unchanged. -/

structure Edit where
  work : Bool
  addr : Bool
  motion : Motion

structure State (σ : Type) (w : ℕ) where
  aux : σ
  head : Fin w
  work : Bits w
  addr : Bits w

variable {σ : Type} {n w : ℕ}

def State.see (p : State σ w) (n : ℕ) : View :=
  ⟨p.work p.head,p.addr p.head,n.testBit p.head.val,decide (p.head.val=0),
    decide (p.head.val+1=w)⟩

def State.go (p : State σ w) (u : σ) (e : Edit) : State σ w :=
  ⟨u,headStep p.head e.motion,write p.work p.head e.work,write p.addr p.head e.addr⟩

def retain (v : View) (d : Motion := .stay) : Edit := ⟨v.work,v.address,d⟩

theorem go_stay (p : State σ w) (u : σ) (n : ℕ) :
    p.go u (retain (p.see n)) = {p with aux := u} := by
  have hw {a : Bits w} (i : Fin w) : write a i (a i) = a := by
    funext j
    by_cases h : j = i <;> simp [write,h]
  simp only [State.go,retain,State.see,hw,headStep]

inductive Cmd (σ : Type)
  | act (f : σ → View → σ × Edit)
  | probe (f : σ → Bool → σ)
  | fail
  | seq (a b : Cmd σ)
  | cond (g : σ → View → Bool) (yes no : Cmd σ)
  | loop (g : σ → View → Bool) (a : Cmd σ)
  | pick (a b : Cmd σ)

def Cmd.det : Cmd σ → Bool
  | .pick _ _ => false
  | .seq a b | .cond _ a b => a.det && b.det
  | .loop _ a => a.det
  | _ => true

infixr:61 " ⨾ " => Cmd.seq

def idle : Cmd σ := .act (fun s v => (s,retain v))

def applyEdit (n : ℕ) (f : σ → View → σ × Edit) (p : State σ w) :=
  let e := f p.aux (p.see n)
  p.go e.1 e.2

def sample (x : Tape n) (f : σ → Bool → σ) (p : State σ w) :=
  {p with aux := f p.aux (bits x (addressOf p.addr))}

inductive Run (x : Tape n) : Cmd σ → State σ w → State σ w → List (Fin n) → Prop
  | act (f p) : Run x (.act f) p (applyEdit n f p) []
  | probe (f p) : Run x (.probe f) p (sample x f p) (ask n (addressOf p.addr))
  | seq {a b p q r t u} : Run x a p q t → Run x b q r u → Run x (.seq a b) p r (t ++ u)
  | pos {p : State σ w} {g : σ → View → Bool} {a b q t} :
      g p.aux (p.see n) = true → Run x a p q t → Run x (.cond g a b) p q t
  | neg {p : State σ w} {g : σ → View → Bool} {a b q t} :
      g p.aux (p.see n) = false → Run x b p q t → Run x (.cond g a b) p q t
  | stop {p : State σ w} {g : σ → View → Bool} {a} :
      g p.aux (p.see n) = false → Run x (.loop g a) p p []
  | step {p : State σ w} {g : σ → View → Bool} {a q r t u} :
      g p.aux (p.see n) = true → Run x a p q t → Run x (.loop g a) q r u →
        Run x (.loop g a) p r (t ++ u)
  | left {a b p q t} : Run x a p q t → Run x (.pick a b) p q t
  | right {a b p q t} : Run x b p q t → Run x (.pick a b) p q t

variable {x : Tape n} {p q r : State σ w} {t u : List (Fin n)} {a b : Cmd σ}
    {g : σ → View → Bool}

theorem seq_iff : Run x (a ⨾ b) p r t ↔
    ∃ q v u, Run x a p q v ∧ Run x b q r u ∧ t = v ++ u := by
  constructor
  · intro h
    cases h with
    | seq l m => exact ⟨_,_,_,l,m,rfl⟩
  · rintro ⟨_,_,_,l,m,rfl⟩
    exact .seq l m

theorem cond_iff : Run x (.cond g a b) p q t ↔
    Run x (if g p.aux (p.see n) then a else b) p q t := by
  constructor
  · intro h
    cases h with
    | pos e u => simpa [e] using u
    | neg e u => simpa [e] using u
  · split
    · exact Run.pos ‹_›
    · exact Run.neg (by simpa using ‹¬ g p.aux (p.see n) = true›)

theorem loop_iff : Run x (.loop g a) p q t ↔
    (if g p.aux (p.see n) then Run x (a ⨾ .loop g a) p q t else q = p ∧ t = []) := by
  constructor
  · intro h
    cases h with
    | stop e => simp [e]
    | step e l m => simpa only [e,if_true] using Run.seq l m
  · split
    next e =>
      intro h
      cases h with
      | seq l m => exact .step e l m
    next e =>
      rintro ⟨rfl,rfl⟩
      exact .stop (by simpa using e)

theorem Run.unique (h : Run x a p q t) (det : a.det = true) (k : Run x a p r u) :
    q = r ∧ t = u := by
  induction h generalizing r u with
  | act | probe => cases k; exact ⟨rfl,rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp det
    cases k with
    | seq s z =>
      obtain ⟨rfl,rfl⟩ := ih l s
      obtain ⟨rfl,rfl⟩ := jh m z
      exact ⟨rfl,rfl⟩
  | pos e _ ih =>
    cases k with
    | pos _ z => exact ih (Bool.and_eq_true_iff.mp det).1 z
    | neg d => simp [e] at d
  | neg e _ ih =>
    cases k with
    | pos d => simp [e] at d
    | neg _ z => exact ih (Bool.and_eq_true_iff.mp det).2 z
  | stop e =>
    cases k with
    | stop => exact ⟨rfl,rfl⟩
    | step d => simp [e] at d
  | step e _ _ ih jh =>
    cases k with
    | stop d => simp [e] at d
    | step _ s z =>
      obtain ⟨rfl,rfl⟩ := ih det s
      obtain ⟨rfl,rfl⟩ := jh det z
      exact ⟨rfl,rfl⟩
  | left | right => cases det

theorem then_iff (h : Run x a p q []) (det : a.det = true) :
    Run x (a ⨾ b) p r t ↔ Run x b q r t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,_,_,s,z,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.unique det s
    exact z
  · intro z
    exact ⟨_,_,_,h,z,rfl⟩

theorem idles (x : Tape n) (p : State σ w) : Run x idle p p [] := by
  have h : applyEdit n (fun s v => (s, retain v)) p = p := go_stay p p.aux n
  simpa only [h] using Run.act (x:=x) (fun s v => (s, retain v)) p

theorem join (l : Run x a p q []) (m : Run x b q r []) : Run x (a ⨾ b) p r [] :=
  Run.seq l m
end FirstBatch.VI.Sweep
