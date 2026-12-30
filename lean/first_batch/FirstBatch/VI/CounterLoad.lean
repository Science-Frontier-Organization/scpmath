import FirstBatch.VI.CounterDivide
import FirstBatch.VI.CounterHigh

/-! # VI. Fixed syntax for evaluating a term into a register

Registers below the output carry all live sources. The evaluator may
use the output and higher registers as temporary storage. A source for
indices need not be injective, so all unused indices can share zero. -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

structure Sources where
  length : ℕ
  here : ℕ
  choice : ℕ
  idx : ℕ → ℕ

def Sources.Below (L : Sources) (i : ℕ) : Prop :=
  L.length < i ∧ L.here < i ∧ L.choice < i ∧ ∀ j, L.idx j < i

def Sources.Reads (L : Sources) (e : Env) (r : R) : Prop :=
  r L.length = e.length ∧ r L.here = e.here ∧ r L.choice = e.choice ∧
  ∀ j, r (L.idx j) = e.idx j

variable {L : Sources} {e : Env} {f g t₁ t₂ : Term}

theorem Sources.Below.mono (h : L.Below i) (hij : i ≤ j) : L.Below j :=
  ⟨Nat.lt_of_lt_of_le h.1 hij,Nat.lt_of_lt_of_le h.2.1 hij,
    Nat.lt_of_lt_of_le h.2.2.1 hij,fun l => Nat.lt_of_lt_of_le (h.2.2.2 l) hij⟩

theorem Sources.Reads.frame (h : L.Reads e r) (hl : L.Below i) (hf : Frame i r s) :
    L.Reads e s :=
  ⟨(hf _ hl.1).trans h.1,(hf _ hl.2.1).trans h.2.1,(hf _ hl.2.2.1).trans h.2.2.1,
    fun l => (hf _ (hl.2.2.2 l)).trans (h.2.2.2 l)⟩

def binary (c d op : Code) := Code.seq c (.seq d op)

def branch (i : ℕ) (u v : Code) : Code :=
  .seq (subtract i (i+1)) (.cond (i+1) v u)

def load (L : Sources) (i : ℕ) : Term → Code
  | .val a => literal i a
  | .len => copy L.length i (i+1)
  | .state => copy L.here i (i+1)
  | .guess => copy L.choice i (i+1)
  | .var a => copy (L.idx a) i (i+1)
  | .add a b => binary (load L i a) (load L (i+1) b) (transfer (i+1) i)
  | .sub a b => binary (load L i a) (load L (i+1) b) (subtract (i+1) i)
  | .mul a b => binary (load L i a) (load L (i+1) b) (multiply i)
  | .div a b => binary (load L i a) (load L (i+1) b) (divide false i)
  | .mod a b => binary (load L i a) (load L (i+1) b) (divide true i)
  | .high a => .seq (load L i a) (topBit i)
  | .cond a b u v =>
      binary (load L i a) (load L (i+1) b) (branch i (load L i u) (load L i v))

def assign (L : Sources) (i j : ℕ) (t : Term) : Code :=
  .seq (load L i t) (move i j)

@[simp] theorem det_load (L : Sources) (i : ℕ) (t : Term) :
    (load L i t).det = true := by
  induction t generalizing i <;> simp [load,binary,branch,Code.det, *]

@[simp] theorem det_assign (L : Sources) (i j : ℕ) (t : Term) :
    (assign L i j t).det = true := by simp [assign,Code.det]

theorem gives_binary {op : Code} (h : Gives k x c r i a)
    (h' : ∀ s, Frame i r s → Gives k x d s (i+1) b)
    (finish : ∀ u, Frame i r u → u i = a → u (i+1) = b → Gives k x op u i m) :
    Gives k x (binary c d op) r i m := by
  obtain ⟨s,p,hf,ha⟩ := h
  obtain ⟨u,q,hg,hb⟩ := h' s hf
  have hl := hg.mono (Nat.le_succ i)
  have eq : u i = a := (hg _ (Nat.lt_succ_self _)).trans ha
  exact ((finish u (hf.trans hl) eq hb).pre q hl).pre p hf

theorem gives_branch (ha : r i = a) (hb : r (i+1) = b)
    (hy : ∀ s, Frame i r s → Gives k x c s i m)
    (hn : ∀ s, Frame i r s → Gives k x d s i j) :
    Gives k x (branch i c d) r i (if a < b then m else j) := by
  let s := update (update r i 0) (i+1) (r (i+1)-r i)
  have hf : Frame i r s := (Frame.write _ (by omega) _).put (by omega) _
  have he : s (i+1) = b-a := by simp [s,ha,hb]
  have e : Exec k x (subtract i (i+1)) r s [] := exec_subtract r (by omega)
  split
  · obtain ⟨u,p,h,g⟩ := hy s hf
    exact ⟨_,e.before (.pos (by omega) p),hf.trans h,g⟩
  · obtain ⟨u,p,h,g⟩ := hn s hf
    exact ⟨_,e.before (.zero (by omega) p),hf.trans h,g⟩

end FirstBatch.VI.Counter
