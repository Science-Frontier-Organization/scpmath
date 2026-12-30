import FirstBatch.VI.SweepRestore
import FirstBatch.VI.CounterCompile
import TapeCompiler
import Mathlib.Data.Fintype.Prod

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}

noncomputable section

def multiplier (J d : ℕ) := (J+1)*(d+1)-1

theorem cells (J d n : ℕ) : span (multiplier J d) n = (J+1) * span d n := by
  unfold span multiplier
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos J) (Nat.succ_pos d)),Nat.mul_assoc]

theorem space (d n : ℕ) : (n+2)^d ≤ 2^(span d n) := by
  have lo : n+2 < 2^((n+2).log2+1) :=
    (Nat.log2_lt (n:=n+2) (k:=(n+2).log2+1) (by omega)).mp (Nat.lt_succ_self _)
  rw [span,Nat.mul_comm,Nat.pow_mul]
  exact (Nat.pow_le_pow_left lo.le d).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))

def initial (J w : ℕ) (hw : 0 < w) : State (Aux J) w :=
  ⟨(0,false),⟨0,hw⟩,fun _ => false,fun _ => false⟩

theorem init_eq (J : ℕ) (h : 0 < L) :
    initial J ((J+1)*L) (Nat.mul_pos (Nat.succ_pos _) h) = base J h (fun _ => 0) := by
  have z (w) : bin w 0 = fun _ => false := by
    funext i
    exact Nat.testBit_lt_two_pow (Nat.two_pow_pos _)
  simp only [initial,base,home,weave_blank,z]

theorem begin_iff {w : ℕ} {c : Code} {x : Tape n} {t : List (Fin n)}
    (hw : 0 < w) (h : 0 < L) (eq : w = (J+1)*L)
    (room : width c ≤ J) (hj : 1 ≤ J) (fit : n < 2^L) :
    (∃ q, Run x (program J c) (initial J w hw) q t) ↔ Accept c (2^L) x t := by
  subst w
  rw [init_eq J h]
  exact program_iff room hj h fit

def build (J : ℕ) (c : Code) (d : ℕ) : Machine :=
  table (labels (program J c) (0,false)) (multiplier J d)

theorem build_det {c : Code} {d : ℕ} (dc : c.det = true) : Deterministic (build J c d) :=
  table_det _ _ (program_det J c dc)

theorem build_iff {c : Code} (room : width c ≤ J) (hj : 1 ≤ J) (d : ℕ)
    (x : Tape n) (t : List (Fin n)) :
    ((build J c d).system n).Run x ((build J c d).start n) t ↔
      Accept c (2^(span d n)) x t := by
  unfold build
  rw [table_iff]
  exact begin_iff (span_pos _ _) (span_pos d n) (cells J d n) room hj (address_room d n)

/-- No change of input length or filtering of recorded probes. -/
theorem reverse_compiler (P : Program) :
    ∃ A : Machine, (P.guesses = 0 → Deterministic A) ∧
      A.family.language = P.language ∧
      ∀ n (x : Tape n) t, (A.system n).Run x (A.start n) t ↔ Success P x t := by
  obtain ⟨c,d,det,eq⟩ := Counter.compile P
  let J := max (width c) 1
  let A := build J c d
  have e (n) (x : Tape n) (t) : (A.system n).Run x (A.start n) t ↔ Success P x t :=
    (build_iff (le_max_left ..) (le_max_right ..) d x t).trans (eq x t _ (space d n)).symm
  refine ⟨A,fun h => build_det (det h),?_,e⟩
  funext n x
  exact propext (exists_congr (fun t => e n x t))

theorem tape_class (k : ℕ → ℕ) : TapeMachine.Class k = Limited k := by
  funext f
  refine propext ⟨contained k f,?_⟩
  rintro ⟨P,ok,rfl⟩
  obtain ⟨A,_,e,trace⟩ := reverse_compiler P
  refine ⟨A,e,?_⟩
  intro n x hx
  have acc : P.language n x := e ▸ (show A.family.language n x from hx)
  obtain ⟨t,r,b⟩ := ok n x acc
  exact ⟨t,(trace n x t).mpr r,b⟩

theorem tape_NL : (fun f => ∃ A : Machine, A.family.language = f) = NL := by
  funext f
  apply propext
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨P,_,e,_⟩ := A.simulate
    exact ⟨P,e⟩
  · rintro ⟨P,rfl⟩
    obtain ⟨A,_,e,_⟩ := reverse_compiler P
    exact ⟨A,e⟩

#print axioms reverse_compiler
#print axioms tape_class
#print axioms tape_NL
end
end FirstBatch.VI.Sweep
