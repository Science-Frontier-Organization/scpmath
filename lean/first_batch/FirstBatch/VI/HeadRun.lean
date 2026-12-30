import FirstBatch.VI.HeadTable

/-!
# VI §8.2. Correspondence of finite accepting computations

One initial silent action loads the start configuration. Thereafter
each source transition takes exactly one arithmetic action. In particular
a dead branch or a nonterminating branch produces no extra language member.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

namespace Arithmetic

variable {Q : Type} [Finite Q] {n k : ℕ} {C D : ℕ → ℕ}
  {x : Tape n} {t : List (Fin n)}

def Enough (M : TM Q) (d : ℕ) := 0 < d ∧ (M.Det ∨ (rows M).length ≤ d)

theorem branches (M : TM Q) :
    ∃ g : ℕ, (M.Det → g = 0) ∧ ∀ n : ℕ, Enough M ((n+2)^g) := by
  by_cases h : M.Det
  · exact ⟨0, fun _ => rfl, fun _ => ⟨by simp, Or.inl h⟩⟩
  obtain ⟨g,b⟩ := Poly.konst (rows M).length
  exact ⟨g, fun hd => (h hd).elim, fun n => ⟨Nat.pow_pos (by omega), Or.inr (b n)⟩⟩

theorem push (M : TM Q) {d : ℕ} (hd : Enough M d) {s u : M.State n}
    (hs : M.Step x s u) :
    ∃ v, v < d ∧ (action M (regs n (code M s) v)).to x = code M u := by
  obtain ⟨hn,e,h,rfl⟩ := hs
  let a : Row Q := (s.ctrl,s.see x,e)
  have p : enabled M n (raw M s) (bits x (raw M s).pos) a :=
    (enabled_iff M x s a).mpr ⟨rfl,rfl⟩
  have m : a ∈ rows M := (row_mem M a).mpr h
  simp only [step_action M hn, dispatch, Action.to]
  rcases hd.2 with det|room
  · obtain ⟨b,hb,l,w⟩ := select_first m p (dest M n (raw M s))
    have he := det _ _ _ _ ((delta_iff M x s b l).mp hb) h
    exact ⟨0, hd.1, w.trans (by rw [dest_eq, he])⟩
  obtain ⟨v,hv,w⟩ := select_all m p (dest M n (raw M s))
  exact ⟨v, Nat.lt_of_lt_of_le hv room, w.trans (dest_eq M s a)⟩

theorem pull (M : TM Q) {s : M.State n} {v : ℕ} (hn : ¬ M.final s.ctrl)
    (h : (action M (regs n (code M s) v)).to x ≠ 2) :
    ∃ u, M.Step x s u ∧ (action M (regs n (code M s) v)).to x = code M u := by
  simp only [step_action M hn, dispatch, Action.to] at h ⊢
  obtain ⟨a,ha,p,w⟩ := selected h
  exact ⟨s.go a.2.2, ⟨hn, a.2.2, (delta_iff M x s a p).mp ha, rfl⟩, w.trans (dest_eq M s a)⟩

theorem forward (M : TM Q) (hc : capacity M n ≤ C n) (hd : Enough M (D n))
    {s : M.State n} (p : M.Run x k s) :
    ∃ t, Goes (flat C D (action M)) x k (code M s) t := by
  induction p with
  | @done s h =>
    rw [(code_one M s).mpr h]
    exact ⟨[], .done⟩
  | @step s u i step _ ih =>
    obtain ⟨v,hv,e⟩ := push M hd step
    obtain ⟨r,hr⟩ := ih
    have b := Nat.lt_of_lt_of_le (code_fit M s) hc
    have l := later (code_live M s step.1).1
    refine ⟨_, Goes.go (R := flat C D (action M)) (v := v) (t := r) b l hv ?_⟩
    change Goes _ x i ((action M (regs n (code M s) v)).to x) r
    rw [e]
    exact hr

theorem backward (M : TM Q) {s : M.State n}
    (p : Goes (flat C D (action M)) x k (code M s) t) : M.Run x k s := by
  induction k generalizing s t with
  | zero =>
    generalize e : code M s = j at p
    cases p
    exact .done ((code_one M s).mp e)
  | succ i ih =>
    cases p with
    | @go _ _ v r _ l _ z =>
      have h := mt (code_one M s).mpr l.1
      obtain ⟨u,step,e⟩ := pull M (x := x) (v := v) h z.not_two
      change Goes _ x i ((action M (regs n (code M s) v)).to x) r at z
      rw [e] at z
      exact .step step (ih z)

theorem at_start (M : TM Q) (hc : capacity M n ≤ C n) (hd : Enough M (D n))
    (x : Tape n) :
    M.language n x ↔ ∃ t, Has (flat C D (action M)) x 0 t := by
  constructor
  · rintro ⟨k,p⟩
    obtain ⟨t,h⟩ := forward M hc hd p
    refine ⟨_, k+1, Goes.go (R := flat C D (action M)) (v := 0) (t := t)
      (Nat.lt_of_lt_of_le (capacity_pos M n) hc) init_live hd.1 ?_⟩
    simp only [flat, start_action, skip, Action.to]
    exact h
  rintro ⟨_,k,p⟩
  cases p with
  | @go i _ v t _ _ _ z =>
    simp only [flat, start_action, skip, Action.to] at z
    exact ⟨i, backward M (C := C) (D := D) z⟩

end Arithmetic
end
end FirstBatch.VI.Textbook.TM
