import FirstBatch.VI.DetTable
import FirstBatch.VI.Patch

/-!
# Exact finite patching, preserving choices and every accepting trace

The short branch is a finite tree. The long branch explicitly checks the
original cap. Otherwise the larger state space used for the tree could
turn a formerly out-of-range jump into an accepting continuation.
-/

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe
namespace DetTable
noncomputable section

def action (N : Nat) (f : Language) (P : Program) (t : Term) (e : Env) : Action :=
  if e.length < N then table N f e
  else if e.here < P.cap e.length then
    ⟨t.eval e,fun b => (if b then P.yes else P.no).eval e⟩
  else Probe.skip e.length 2

theorem express (N f P t) : Inst (action N f P t) := by
  unfold action
  apply Inst.pick (len.lt (Num.k N)) (table_inst N f)
  apply Inst.pick (state.lt (Num.cap P len))
  · exact ⟨normal.eval t,fun b => normal.eval (if b then P.yes else P.no)⟩
  · exact Inst.skip len (Num.k 2)

def exponent (N : Nat) (P : Program) := P.power + N + 3
def capacity (N : Nat) (P : Program) (n : Nat) := (n+2)^(exponent N P+2)
def rules (N : Nat) (f : Language) (P : Program) (t : Term) :=
  flat (capacity N P) P.branching (action N f P t)

variable {N n q i : Nat} {f : Language} {P : Program} {t : Term}
  {x : Tape n} {w : List (Fin n)}

theorem cap_short (N : Nat) (P : Program) (n : Nat) : bound N ≤ capacity N P n := by
  have g : 2^(N+3) = 2^(N+1)*2*2 := by
    rw [Nat.pow_succ _ (N+2),Nat.pow_succ _ (N+1)]
  have a : 0 < 2^(N+1) := Nat.pow_pos (by decide)
  apply Nat.le_trans (show bound N ≤ 2^(N+3) by unfold bound; omega)
  apply Nat.le_trans (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) _)
  exact Nat.pow_le_pow_right (by omega) (by unfold exponent; omega)

theorem cap_long (N : Nat) (P : Program) (n : Nat) : P.cap n ≤ capacity N P n :=
  Nat.pow_le_pow_right (by omega : 0 < n+2) (by unfold exponent; omega)

theorem act_short (hn : n < N) (q v : Nat) :
    action N f P t (regs n q v) = table N f (regs n q v) :=
  if_pos (show (regs n q v).length < N from hn)

theorem act_invalid (hn : N ≤ n) (h : ¬q < P.cap n) (v : Nat) :
    (rules N f P t).jump x q v = 2 := by
  simp only [rules,flat,action,regs,if_neg (Nat.not_lt.mpr hn),if_neg h,Action.to,Probe.skip]

theorem act_long (hn : N ≤ n) (guard : P.guard = .read t)
    (hq : q < P.cap n) (v : Nat) :
    (rules N f P t).reads n q v = (ordinary P).reads n q v ∧
    (rules N f P t).jump x q v = (ordinary P).jump x q v := by
  simp only [rules,flat,ordinary,action,regs,if_neg (Nat.not_lt.mpr hn),if_pos hq,
    Action.to,guard,Formula.queries,Formula.eval]
  constructor <;> trivial

theorem old_run (hn : N ≤ n) (guard : P.guard = .read t)
    (a : Goes (rules N f P t) x i q w) : Goes (ordinary P) x i q w := by
  induction a with
  | done => exact .done
  | @go i q v w _ l hv k ih =>
    have hq : q < P.cap n := by
      by_contra h
      exact k.not_two (act_invalid hn h v)
    obtain ⟨a,b⟩ := act_long (x:=x) (f:=f) hn guard hq v
    rw [a]
    rw [b] at ih
    exact .go hq l hv ih

theorem new_run (hn : N ≤ n) (guard : P.guard = .read t)
    (a : Goes (ordinary P) x i q w) : Goes (rules N f P t) x i q w := by
  induction a with
  | done => exact .done
  | @go i q v w hq l hv _ ih =>
    obtain ⟨a,b⟩ := act_long (x:=x) (f:=f) hn guard hq v
    rw [← a]
    exact .go (Nat.lt_of_lt_of_le hq (cap_long N P n)) l hv (by rw [b]; exact ih)

theorem long_iff (hn : N ≤ n) (guard : P.guard = .read t) :
    Has (rules N f P t) x q w ↔ Has (ordinary P) x q w :=
  exists_congr (fun _ => ⟨old_run hn guard,new_run hn guard⟩)

/-- A live instruction whose action is independent of the guess. -/
theorem one_step {R : Rules} {s : Nat} {z : List (Fin n)}
    (hq : q < R.cap n) (l : live q) (hv : 0 < R.choices n)
    (r : ∀ v, R.reads n q v = z) (j : ∀ v, R.jump x q v = s) :
    Has R x q w ↔ ∃ u, w = z ++ u ∧ Has R x s u := by
  constructor
  · rintro ⟨k,a⟩
    cases a with
    | done => exact False.elim (l.1 rfl)
    | @go i _ v w _ _ _ h =>
      rw [j] at h
      exact ⟨w,by rw [r],i,h⟩
  · rintro ⟨u,rfl,i,h⟩
    rw [← r 0]
    exact ⟨i+1,.go hq l hv (by rw [j]; exact h)⟩

theorem yes_iff {R : Rules} : Has R x 1 w ↔ w = [] := by
  constructor
  · rintro ⟨i,h⟩
    cases h with
    | done => rfl
    | go _ l => exact False.elim (l.1 rfl)
  · rintro rfl
    exact ⟨0,.done⟩

theorem no_run {R : Rules} : ¬ Has R x 2 w :=
  fun ⟨_,h⟩ => h.not_two rfl

theorem available (hn : n < N) (x : Tape n) (hi : i ≤ n) :
    code (past x i) < (rules N f P t).cap n := by
  apply Nat.lt_of_lt_of_le _ (cap_short N P n)
  exact code_lt (by rw [past_length x hi]; omega)

theorem short_iff (hn : n < N) (x : Tape n) {i : Nat} (hi : i ≤ n) (w : List (Fin n)) :
    Has (rules N f P t) x (code (past x i)) w ↔
      f n x ∧ w = (List.finRange n).drop i := by
  classical
  have hv : 0 < (rules N f P t).choices n := Nat.pow_pos (by omega : 0 < n+2)
  have hq : code (past x i) < (rules N f P t).cap n := available hn x hi
  rcases Nat.eq_or_lt_of_le hi with rfl|a
  · rw [Sim.silent (s:=if f _ x then 1 else 2) hq (code_live _) hv,
      List.drop_eq_nil_of_le (Nat.le_of_eq List.length_finRange)]
    · split
      · next h => simp [h,yes_iff]
      · next h => simp [h,no_run]
    · intro v
      simp only [rules,flat,act_short hn,table_end hn,Probe.skip,no_ask]
    · intro v
      simp only [rules,flat,act_short hn,table_end hn,Probe.skip,Action.to]
  · have r (v) : (rules N f P t).reads n (code (past x i)) v = [⟨i,a⟩] := by
      simp only [rules,flat,act_short hn,table_read hn x a,ask,dif_pos a]
    have j (v) : (rules N f P t).jump x (code (past x i)) v = code (past x (i+1)) := by
      simp only [rules,flat,act_short hn,table_read hn x a,Action.to,bits,dif_pos a,past_succ x a]
    have idx : i < (List.finRange n).length := by simpa
    rw [one_step hq (code_live _) hv r j,List.drop_eq_getElem_cons idx,List.getElem_finRange]
    constructor
    · rintro ⟨u,rfl,h⟩
      obtain ⟨p,rfl⟩ := (short_iff hn x (i:=i+1) a u).mp h
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl,(short_iff hn x (i:=i+1) a _).mpr ⟨p,rfl⟩⟩
termination_by n-i

end
end DetTable

/-- Exact finite control patching for arbitrary programs. Every accepting
trace is preserved above the cutoff. Below it, the trace is exactly
0, ..., n-1 and therefore has zero reread cost. -/
theorem patch_once (P : Program) (N : Nat) (f : Language) :
    ∃ A : Program, Single A ∧ A.guesses = P.guesses ∧
      (∀ {n} (x : Tape n) w, n < N → (Success A x w ↔ f n x ∧ w = List.finRange n)) ∧
      (∀ {n} (x : Tape n) w, N ≤ n → (Success A x w ↔ Success P x w)) := by
  obtain ⟨B,⟨t,guard⟩,d,g⟩ := single_probe P
  obtain ⟨A,s,_,e,h⟩ := write_program (DetTable.express N f B t)
    (DetTable.exponent N B) B.guesses
  refine ⟨A,s,e.trans d,?_,?_⟩
  · intro n x w hn
    rw [counted,h]
    have a := DetTable.short_iff (P:=B) (t:=t) (f:=f) hn x (Nat.zero_le _) w
    simpa only [DetTable.past,List.take_zero,List.drop_zero,
      show DetTable.code [] = 0 from rfl] using a
  · intro n x w hn
    rw [counted,h,← g, counted]
    exact DetTable.long_iff hn guard

#print axioms patch_once
end FirstBatch.VI
