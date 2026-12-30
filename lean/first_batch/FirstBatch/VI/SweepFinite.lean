import FirstBatch.VI.SweepEnds
import FirstBatch.VI.SweepExact

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


/-! Termination at the level of the actual fixed two-track rule table.
There is no restriction to computations extendible to an accepting one. -/

variable {n : ℕ} {x : Tape n}

def Below (A : Machine) (x : Tape n) (q p : A.Config n) : Prop :=
  (A.system n).internal p q ∨ ∃ i, (A.system n).query p i (x i) q

def AllHalt (A : Machine) := ∀ n (x : Tape n), Acc (Below A x) (A.start n)

theorem AllHalt.no_chain {A : Machine} (h : AllHalt A)
    (x : Tape n) (p : ℕ → A.Config n) (e : p 0 = A.start n) :
    ¬ ∀ i, Below A x (p (i+1)) (p i) := by
  intro v
  have w : ∀ q, Acc (Below A x) q → ∀ i, p i ≠ q := by
    intro q a
    induction a with
    | intro q _ ih =>
      rintro i rfl
      exact ih _ (v i) (i+1) rfl
  exact w _ (h n x) _ e

noncomputable section
variable {σ : Type} {a : Cmd σ} {s : σ} (L : Labels a s) (d : ℕ)

lemma table_acc {u : List (Cmd σ) × State σ (span d n)}
    (f : Acc (Down x) u) (m : u.1 ∈ PCs a) :
    Acc (Below (table L d) x) (cfg L d n u.1 u.2) := by
  induction f with
  | intro u _ ih =>
    obtain ⟨l,p⟩ := u
    change l ∈ PCs a at m
    change Acc _ (cfg L d n l p)
    constructor
    intro q e
    rcases e with (g|⟨big,g⟩)|⟨i,hi,g⟩
    · obtain ⟨z,k,e,b,rfl⟩ := (step_iff L d n l p m _ _).mp g
      exact ih _ (.move b .silent) (pc_next m b)
    · change n ≤ addressOf p.addr at big
      obtain ⟨z,k,e,b,rfl⟩ := (step_iff L d n l p m _ _).mp g
      have r : Reply x (addressOf p.addr) (some false) [] := by
        simpa only [bits,ask,dif_neg (not_lt.mpr big)] using Reply.read (x:=x) (i:=addressOf p.addr)
      exact ih _ (.move b r) (pc_next m b)
    · change addressOf p.addr = i.val at hi
      obtain ⟨z,k,e,b,rfl⟩ := (step_iff L d n l p m _ _).mp g
      have r : Reply x (addressOf p.addr) (some (x i)) [i] := by
        rw [hi]
        simpa only [bits,ask,dif_pos i.isLt] using Reply.read (x:=x) (i:=i.val)
      exact ih _ (.move b r) (pc_next m b)

theorem table_halts (h : ∀ n (x : Tape n), Safe x a (blank s d n)) : AllHalt (table L d) := by
  intro n x
  have e : cfg L d n [a] (blank s d n) = (table L d).start n := by
    unfold cfg blank
    simp only [L.first]
    rfl
  rw [← e]
  exact table_acc L d (u:=([a],blank s d n)) (h n x).terminates (entry a)

#print axioms table_halts
#print axioms AllHalt.no_chain
end
end FirstBatch.VI.Sweep
