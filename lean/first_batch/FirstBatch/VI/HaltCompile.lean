import FirstBatch.VI.HaltGuard

/-! # Compilation to the fixed syntax, with clock behaviour on both outcomes -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program} {s m q v : ℕ}

structure Compiled (P T : Program) : Prop where
  guard : Mirrors P P.guard T.guard
  room : ∀ n, bound P n ≤ T.cap n
  guesses : T.guesses = P.guesses
  single : Single P → Single T
  sends : ∀ e (b : Bool), (if b then T.yes else T.no).eval e = send P e b

theorem compile (P : Program) : ∃ T : Program, Compiled P T := by
  obtain ⟨u,hu⟩ := bound_poly P
  obtain ⟨G,hg,h⟩ := mirror P P.guard
  obtain ⟨y,hy⟩ := num_send P true
  obtain ⟨z,hz⟩ := num_send P false
  refine ⟨⟨u,P.guesses,G,y,z⟩,hg,fun n => Nat.le_trans (hu n)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right u 2)),rfl,?_,?_⟩
  · rintro ⟨a,ha⟩
    exact h a ha
  intro e b
  cases b
  · exact hz e
  · exact hy e

namespace Compiled

lemma choices (c : Compiled P T) : (ordinary T).choices n = (ordinary P).choices n := by
  simp only [ordinary,Program.branching,c.guesses]

lemma old_env (l : Linked P n s m q) (active : live q) (v : ℕ) :
    shadow P (regs n s v) = regs n q v := by
  simp only [shadow,regs,(l.data active).2]

lemma reads (c : Compiled P T) (l : Linked P n s m q) (active : live q)
    (fuel : 0 < m) :
    (ordinary T).reads n s v = (ordinary P).reads n q v := by
  have h : 0 < remaining P n s := by rw [(l.data active).1]; exact fuel
  have r := c.guard.trace (regs n s v) h
  rw [old_env l active] at r
  exact r

lemma timeout (c : Compiled P T) (h : remaining P n s = 0) :
    (ordinary T).reads n s v = [] := c.guard.zero (regs n s v) h

lemma jump (c : Compiled P T) (l : Linked P n s m q) (active : live q) :
    (ordinary T).jump x s v =
      if m = 0 then 2 else destination P n m ((ordinary P).jump x q v) := by
  have hr := (l.data active).1
  change (if T.guard.eval x (regs n s v) then T.yes else T.no).eval (regs n s v) = _
  rw [c.sends,send,old_env l active]
  change (if remaining P n s = 0 then 2 else destination P n (remaining P n s) _) = _
  rw [hr]
  by_cases h : m = 0
  · simp only [if_pos h]
  have hp : 0 < remaining P n s := by omega
  rw [c.guard.eval x (regs n s v) hp,old_env l active]
  rfl

lemma fits (c : Compiled P T) (hm : m ≤ P.cap n) (hq : q < P.cap n) :
    store P n m q < T.cap n :=
  Nat.lt_of_lt_of_le (store_lt hq hm) (c.room n)

end Compiled
end FirstBatch.VI.Halt
