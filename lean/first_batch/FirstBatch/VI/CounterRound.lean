import FirstBatch.VI.CounterChoice

/-! # VI. From a branch word to exactly one guard evaluation and the next state -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}
open Function

namespace Sim
variable {P : Program} {A : Term} {q : P.Q n} {z : P.V n}

def input (A : Term) : Code := .seq (load src 4 A) (.query 4)

def dispatch (P : Program) : Code :=
  .cond 4 (assign src 4 1 (P.clip P.no)) (assign src 4 1 (P.clip P.yes))

def restore : Code := .seq (clear 2) (load src 4 flag)

def fixed (P : Program) (A : Term) : Code :=
  .seq (input A) (.seq (dispatch P) restore)

def round (P : Program) (A : Term) : Code :=
  .seq (choose P) (fixed P A)

def next (x : Tape n) (q : P.Q n) (z : P.V n) :=
  P.next n q z (P.guard.eval x (P.env n q z))

@[simp] theorem det_fixed (P : Program) (A : Term) : (fixed P A).det = true := by
  simp [fixed,input,dispatch,restore,Code.det]

theorem det_round (h : P.guesses = 0) (A : Term) : (round P A).det = true := by
  simp [round,Code.det,det_choose h]

lemma exec_input (h : Room P A n k) (hg : P.guard=.read A) (hr : Loaded q z r) :
    ∃ s, Exec k x (input A) r s (trace (P.code n q z)) ∧ Loaded q z s ∧
      s 4 = (P.guard.eval x (P.env n q z)).toNat := by
  obtain ⟨s,p,hf,he⟩ := exec_load (x:=x) A src_below hr (P.env_bound n q z) h.guard
  rw [P.trace_code,hg,Formula.queries,Formula.eval,← he]
  exact ⟨_,p.before (.query s 4),hr.frame (hf.put (by omega) _),update_self ..⟩

lemma exec_dispatch (h : Room P A n k) (hr : Loaded q z r) {b : Bool}
    (hb : r 4 = b.toNat) :
    ∃ s, Exec k x (dispatch P) r s [] ∧ Loaded (P.next n q z b) z s := by
  have hk : need P n (P.clip (if b then P.yes else P.no)) < k := by
    cases b
    · exact h.no
    · exact h.yes
  obtain ⟨s,p,hf⟩ := exec_assign (x:=x) (P.clip (if b then P.yes else P.no))
    src_below (by decide : (1:ℕ) < 4) hr (P.env_bound n q z) hk
  rw [P.clip_ok] at hf
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · cases b
    · exact .zero hb p
    · exact .pos (by rw [hb]; decide) p
  · exact (hf 0 (by decide)).trans hr.1
  · exact (hf 1 (by decide)).trans (update_self ..)
  · exact (hf 2 (by decide)).trans hr.2.2.1
  · exact fun j => (hf 3 (by decide)).trans (hr.2.2.2 j)

lemma exec_restore (h : Room P A n k) (hr : Loaded q z r) :
    ∃ s, Exec k x restore r s [] ∧ Ready q s := by
  have h₀ : Loaded q (blank P n) (update r 2 0) :=
    ⟨hr.1,hr.2.1,rfl,hr.2.2.2⟩
  obtain ⟨s,p,hf,he⟩ := exec_load (x:=x) flag src_below h₀
    (P.env_bound n q (blank P n)) h.flag
  exact ⟨s,(exec_clear ..).before p,h₀.frame hf,by rw [he,flag_live]⟩

lemma exec_fixed (h : Room P A n k) (hg : P.guard=.read A) (hr : Loaded q z r) :
    ∃ s, Exec k x (fixed P A) r s (trace (P.code n q z)) ∧ Ready (next x q z) s := by
  obtain ⟨s,p,hs,he⟩ := exec_input (x:=x) h hg hr
  obtain ⟨u,f,hu⟩ := exec_dispatch (x:=x) h hs he
  obtain ⟨v,g,hv⟩ := exec_restore (x:=x) h hu
  exact ⟨v,p.after (f.before g),hv⟩

theorem forward_round (h : Room P A n k) (hg : P.guard=.read A) (hr : Ready q r)
    (z : P.V n) :
    ∃ s, Exec k x (round P A) r s (trace (P.code n q z)) ∧ Ready (next x q z) s := by
  obtain ⟨s,p,hs⟩ := forward_choice (x:=x) h hr z
  obtain ⟨u,f,hu⟩ := exec_fixed (x:=x) h hg hs
  exact ⟨u,p.before f,hu⟩

theorem back_round (h : Room P A n k) (hg : P.guard=.read A) (hr : Ready q r)
    (p : Exec k x (round P A) r s t) :
    ∃ z : P.V n, t = trace (P.code n q z) ∧ Ready (next x q z) s := by
  obtain ⟨u,_,_,f,g,rfl⟩ := p.parts
  obtain ⟨rfl,z,hu⟩ := back_choice h hr f
  obtain ⟨v,e,hv⟩ := exec_fixed (x:=x) h hg hu
  obtain ⟨rfl,rfl⟩ := g.unique (det_fixed ..) e
  exact ⟨z,rfl,hv⟩

end Sim
end FirstBatch.VI.Counter
