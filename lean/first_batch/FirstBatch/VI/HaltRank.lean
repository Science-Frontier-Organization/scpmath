import FirstBatch.VI.HaltBranches

/-! # A strictly decreasing rank for actual steps in all configurations -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program} {q m : ℕ}

def stride (T : Program) (n : ℕ) := T.C.bound n + 2

def level (P T : Program) (n s : ℕ) :=
  if s = 1 ∨ s = 2 then 0 else stride T n * (remaining P n s + 1)

def rank (P T : Program) {n : ℕ} : T.State n → ℕ
  | .inl q => level P T n q.val
  | .inr (q,_,j,_) => stride T n * remaining P n q.val + (T.C.bound n + 1 - j.val)

lemma level_store (h : q < P.cap n) (T : Program) (m : ℕ) :
    level P T n (store P n m q) ≤ stride T n * (m+1) := by
  have l := linked h m
  unfold level
  split
  · exact Nat.zero_le _
  next a =>
    have hq := l.active.mp (show live _ from ⟨fun h => a (.inl h),fun h => a (.inr h)⟩)
    rw [(l.data hq).1]
    exact Nat.le_refl _

lemma level_dest (P T : Program) (n q m : ℕ) (h : m ≠ 0) :
    level P T n (destination P n m q) ≤ stride T n * m := by
  unfold destination
  split
  next hq => exact Nat.le_trans (level_store hq T (m-1)) (Nat.mul_le_mul_left _ (by omega))
  exact Nat.zero_le _

lemma level_send (P T : Program) (e : Env) (b : Bool) :
    level P T e.length (send P e b) ≤ stride T e.length * remaining P e.length e.here := by
  unfold send
  split
  · exact Nat.zero_le _
  next h => exact level_dest _ _ _ _ _ h

namespace Compiled

lemma next_level (c : Compiled P T) (q : T.Q n) (v : T.V n) (b : Bool) :
    level P T n (T.next n q v b).val ≤ stride T n * remaining P n q.val := by
  unfold Program.next
  simp only [c.sends]
  split
  · exact level_send P T (T.env n q v) b
  exact Nat.zero_le _

lemma tick {q : T.Q n} {v : T.V n} {j : T.PC n} {k}
    (e : (T.code n q v)[j.val]? = some k) :
    T.C.bound n + 1 - (T.inc n j).val < T.C.bound n + 1 - j.val := by
  have h : j.val < (T.code n q v).length := (List.getElem?_eq_some_iff.mp e).choose
  have h' : (T.code n q v).length ≤ T.C.bound n := T.C.count _ _
  change T.C.bound n + 1 - min (j.val+1) (T.C.bound n) < _
  omega

theorem decreases (c : Compiled P T) {s u : T.State n} (h : Advance T x s u) :
    rank P T u < rank P T s := by
  change T.silent n s u ∨ ∃ i, T.probe n s i (x i) u at h
  cases s with
  | inl q =>
    simp only [Program.silent,Program.probe] at h
    rcases h with ⟨⟨a,b⟩,v,rfl⟩|⟨i,f⟩
    · rw [rank,rank,level,if_neg (by omega),Nat.mul_succ]
      unfold stride
      omega
    · exact f.elim
  | inr z =>
    obtain ⟨q,v,j,a⟩ := z
    cases e : (T.code n q v)[j.val]? with
    | none =>
      simp [Program.silent,Program.probe,e] at h
      subst u
      rw [rank,rank]
      have := c.next_level q v (T.C.out a)
      have := j.isLt
      omega
    | some k =>
      have step := tick e
      cases k with
      | localOp f =>
        simp [Program.silent,Program.probe,e] at h
        subst u
        rw [rank,rank]
        omega
      | query i f =>
        simp [Program.silent,Program.probe,e] at h
        subst u
        rw [rank,rank]
        omega

end Compiled
end FirstBatch.VI.Halt
