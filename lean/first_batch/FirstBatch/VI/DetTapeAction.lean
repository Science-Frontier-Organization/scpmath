import FirstBatch.VI.DetTapeSeek

/-! # VI. A deterministic action using at most one query per transition -/

namespace FirstBatch.VI.DetTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Sweep

variable {A : Machine} {n v : ℕ} {x : Tape n} {q r : A.Config n}
  {s t : List (Fin n)}

def select (A : Machine) (n : ℕ) (u : Raw) : Action :=
  let d := seek A A.enc n u none A.rules
  if d = 2 then ⟨u.addr,fun b => seek A A.enc n u (some b) A.rules⟩ else skip n d

def action (A : Machine) (e : Env) : Action :=
  if e.here=0 then skip e.length (A.enc e.length ⟨0,1,0,0⟩)
  else select A e.length (Raw.unpack (A.radix e.length) e.here)

theorem fixed (A : Machine) : Inst (action A) := by
  have h : Arithmetic A.enc := fun hf => A.enc_num hf
  have f := raw_fields A
  have g := seek_num (A:=A) h f none A.rules
  apply Inst.pick (state.eq (Num.k 0)) (Inst.skip len (A.enc_num initial_fields))
  exact Inst.pick (g.eq (Num.k 2))
    ⟨f.2.2.2,fun b => seek_num (A:=A) h f (some b) A.rules⟩ (Inst.skip len g)

theorem start (A : Machine) (n v : ℕ) :
    action A (regs n 0 v) = skip n (A.code n (A.start n)) :=
  A.code_start n v

theorem step (ha : ¬ A.accepts n q) (v : ℕ) :
    action A (regs n (A.code n q) v) = select A n (A.raw n q) := by
  obtain ⟨b,e⟩ := A.code_live n q ha
  simp only [action,regs,if_neg (by omega : A.code n q ≠ 0),e]

lemma code_not_two (A : Machine) (n : ℕ) (r : A.Config n) : A.code n r ≠ 2 := by
  by_cases h : A.accepts n r
  · rw [(A.code_one ..).mpr h]; decide
  · have := (A.code_live n r h).1
    omega

theorem move_action (hd : Deterministic A) (h : A.move x q r s) :
    ¬ A.accepts n q ∧
    ask n (action A (regs n (A.code n q) 0)).atBit = s ∧
    (action A (regs n (A.code n q) 0)).to x = A.code n r := by
  obtain ⟨ans,⟨live,a,ha,e₁,e₂,ea,rfl⟩,hs⟩ := h
  have hv := (A.match_view n q a).mpr ⟨e₁,e₂⟩
  have ht := seek_exact hd ha hv ea A.enc
  rw [A.raw_step] at ht
  change _ = A.code n (A.applyRule n q a) at ht
  refine ⟨live,?_⟩
  rw [step live]
  cases ans with
  | none =>
    have hn : seek A A.enc n (A.raw n q) none A.rules ≠ 2 :=
      fun h => code_not_two A n _ (ht.symm.trans h)
    simp only [select,if_neg hn]
    rw [ht]
    exact ⟨(no_ask n).trans hs.symm,rfl⟩
  | some b =>
    obtain ⟨eb,rfl⟩ := hs
    rw [select,no_silent hd ha hv ea]
    simp only [if_true,Action.to]
    change ask n (addressOf q.2.2.2) = ask n (addressOf q.2.2.2) ∧
      seek A A.enc n (A.raw n q) (some (bits x (addressOf q.2.2.2))) A.rules = _
    rw [eb,ht]
    exact ⟨rfl,rfl⟩

lemma found_move {ans : Option Bool} (hl : ¬ A.accepts n q)
    (h : seek A A.enc n (A.raw n q) ans A.rules ≠ 2)
    (hs : Machine.response x (addressOf q.2.2.2) ans s) :
    ∃ r, A.move x q r s ∧ seek A A.enc n (A.raw n q) ans A.rules = A.code n r := by
  obtain ⟨a,ha,hv,e,b⟩ := seek_found h
  obtain ⟨h₁,h₂⟩ := (A.match_view n q a).mp hv
  rw [A.raw_step] at b
  exact ⟨_,⟨ans,⟨hl,a,ha,h₁,h₂,e,rfl⟩,hs⟩,b⟩

theorem action_move (hl : ¬ A.accepts n q)
    (h : (action A (regs n (A.code n q) v)).to x ≠ 2) :
    ∃ r, A.move x q r (ask n (action A (regs n (A.code n q) v)).atBit) ∧
      (action A (regs n (A.code n q) v)).to x = A.code n r := by
  rw [step hl,select] at h ⊢
  split at h
  · rename_i e
    rw [if_pos e]
    exact found_move hl h ⟨rfl,rfl⟩
  · rename_i e
    rw [if_neg e]
    exact found_move hl (ans:=none) h (no_ask n)

end FirstBatch.VI.DetTape
