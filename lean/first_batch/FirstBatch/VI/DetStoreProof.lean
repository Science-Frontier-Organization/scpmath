import FirstBatch.VI.DetStoreProgram

/-!
# VI §6.5 — correctness of the internal simulation

A macro step may need many rounds to form the divisor for extracting a
stored bit. `Advance` records the strict decrease of the remaining fuel
on accepting continuations. This rules out spurious finite acceptance
even when the old machine has infinite runs.
-/

namespace FirstBatch.VI.Store
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {n m q s r j k d : Nat} {A : Loop} {P : Program} {t : Term}
  {C : Nat → Nat} {x : Tape n} {w : List (Fin n)}

structure Advance (R : Rules) (x : Tape n) (q r : Nat) : Prop where
  back : ∀ {k w}, Goes R x k q w → ∃ i, i < k ∧ Goes R x i r w
  lift : ∀ {w}, Has R x r w → Has R x q w

theorem Advance.trans {R : Rules} (h : Advance R x q s) (g : Advance R x s r) :
    Advance R x q r := by
  refine ⟨?_,fun p => h.lift (g.lift p)⟩
  intro k w p
  obtain ⟨i,hi,p⟩ := h.back p
  obtain ⟨j,hj,p⟩ := g.back p
  exact ⟨j,Nat.lt_trans hj hi,p⟩

theorem Advance.silent {R : Rules} (hq : q < R.cap n) (l : live q) (hv : 0 < R.choices n)
    (a : ∀ v, R.reads n q v = []) (b : ∀ v, R.jump x q v = s) : Advance R x q s := by
  refine ⟨?_,fun p => (Sim.silent hq l hv a b).mpr p⟩
  intro k w p
  cases p with
  | done => exact False.elim (l.1 rfl)
  | @go i _ v w _ _ _ p =>
    rw [a,List.nil_append]
    rw [b] at p
    exact ⟨i,Nat.lt_succ_self _,p⟩

abbrev index (t : Term) (m q : Nat) := t.eval (regs m q 0)
abbrev depth (t : Term) (m q : Nat) := min (index t m q) m
abbrev saved (A : Loop) (d : Nat) (x : Tape n) (m q : Nat) :=
  entry A d n m (packed x m) q
abbrev stage (A : Loop) (d : Nat) (x : Tape n) (m q j : Nat) :=
  run A d n m (packed x m) q j (2^j)
abbrev next (P : Program) (x : Tape n) (m q : Nat) :=
  (ordinary P).jump (window m x) q 0

theorem target_eq (P : Program) (e : Env) (b : Bool) :
    target P e b = (if b then P.yes else P.no).eval e := by
  cases b <;> rfl

theorem jump_eq (g : P.guard = .read t) (x : Tape n) (m q) :
    target P (regs m q 0) (savedBit m (packed x m) (index t m q) (2^(depth t m q))) =
      next P x m q := by
  rw [read_packed,target_eq]
  simp only [next,ordinary,g,Formula.eval,index]

theorem stage_room (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (x : Tape n) (hq : q < P.cap m) (hj : j ≤ m) :
    stage A d x m q j < C n := by
  have h : P.cap m ≤ P.cap n := Nat.pow_le_pow_left (Nat.add_le_add_right le 2) _
  exact slot_bound le sz room (packed_lt x m) (Nat.le_trans hq h) hj

theorem shift (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (x : Tape n) (hq : q < P.cap m) (hj : j < depth t m q) :
    Advance (rules A d P t C) x (stage A d x m q j) (stage A d x m q (j+1)) := by
  have a := Nat.le_trans (Nat.le_of_lt hj) (Nat.min_le_right _ _)
  have h (v) : act A d P t (regs n (stage A d x m q j) v) =
      Probe.skip n (stage A d x m q (j+1)) := by
    rw [run_eval le sz a]
    simp only [runStep,if_pos hq,if_pos hj,stage,Nat.pow_succ]
  apply Advance.silent (R:=rules A d P t C) (n:=n) (stage_room le sz room x hq a)
    (slot_live ..) (by decide : 0 < 1)
  · intro v
    simp only [rules,flat,h,Probe.skip,no_ask]
  · intro v
    simp only [rules,flat,h,Probe.skip,Action.to]

theorem extract (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (x : Tape n) (hq : q < P.cap m) :
    Advance (rules A d P t C) x (stage A d x m q (depth t m q))
      (saved A d x m (next P x m q)) := by
  have a : depth t m q ≤ m := Nat.min_le_right _ _
  have h (v) : act A d P t (regs n (stage A d x m q (depth t m q)) v) =
      Probe.skip n (saved A d x m (next P x m q)) := by
    rw [run_eval le sz a]
    change (if q < P.cap m then
      if depth t m q < depth t m q then _
      else Probe.skip n (entry A d n m (packed x m)
        (target P (regs m q 0) (savedBit m (packed x m) (index t m q) (2^(depth t m q)))))
      else _) = _
    rw [if_pos hq,if_neg (Nat.lt_irrefl _),jump_eq g]
  apply Advance.silent (R:=rules A d P t C) (n:=n) (stage_room le sz room x hq a)
    (slot_live ..) (by decide : 0 < 1)
  · intro v
    simp only [rules,flat,h,Probe.skip,no_ask]
  · intro v
    simp only [rules,flat,h,Probe.skip,Action.to]

theorem scan (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (x : Tape n) (hq : q < P.cap m) {j : Nat}
    (hj : j ≤ depth t m q) :
    Advance (rules A d P t C) x (stage A d x m q j)
      (saved A d x m (next P x m q)) := by
  rcases Nat.eq_or_lt_of_le hj with rfl|a
  · exact extract le sz room g x hq
  · exact (shift le sz room x hq a).trans (scan le sz room g x hq (j:=j+1) a)
termination_by depth t m q - j

theorem advance (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (x : Tape n) (hq : q < P.cap m) (l : live q) :
    Advance (rules A d P t C) x (saved A d x m q) (saved A d x m (next P x m q)) := by
  rw [show saved A d x m q = stage A d x m q 0 from if_pos l]
  exact scan le sz room g x hq (Nat.zero_le _)

theorem valid (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (l : live q)
    (a : Goes (rules A d P t C) x k (saved A d x m q) w) : q < P.cap m := by
  by_contra h
  have b (v) : (rules A d P t C).jump x (saved A d x m q) v = 2 := by
    rw [show saved A d x m q = stage A d x m q 0 from if_pos l]
    simp only [rules,flat,stage,run_eval le sz (Nat.zero_le _),runStep,if_neg h,
      Probe.skip,Action.to]
  have active : live (saved A d x m q) := (entry_live ..).mpr l
  generalize saved A d x m q = r at a active b
  cases a with
  | done => exact False.elim (active.1 rfl)
  | @go _ _ v _ _ _ _ a => exact a.not_two (b v)

theorem forward (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (det : P.guesses = 0)
    {u : List (Fin m)} (a : Goes (ordinary P) (window m x) k q u) :
    Has (rules A d P t C) x (saved A d x m q) [] := by
  induction a with
  | done =>
    rw [saved,entry_yes]
    exact ⟨0,.done⟩
  | @go k q v w hq l hv _ ih =>
    have hv0 : v = 0 := by simpa [ordinary,Program.branching,det] using hv
    subst v
    exact (advance le sz room g x hq l).lift ih

theorem backward (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t)
    (a : Goes (rules A d P t C) x k (saved A d x m q) w) :
    w = [] ∧ ∃ u, Has (ordinary P) (window m x) q u := by
  induction k using Nat.strongRecOn generalizing q w with
  | ind k ih =>
    by_cases l : live q
    · have hq := valid le sz l a
      obtain ⟨b,hb,z⟩ := (advance le sz room g x hq l).back a
      obtain ⟨e,u,i,h⟩ := ih b hb z
      have hv : 0 < (ordinary P).choices m := Nat.pow_pos (by omega : 0 < m+2)
      exact ⟨e,_,i+1,.go hq l hv h⟩
    · have h : q = 1 ∨ q = 2 := by unfold live at l; omega
      rcases h with rfl|rfl
      · rw [saved,entry_yes] at a
        exact ⟨DetTable.yes_iff.mp ⟨_,a⟩,[],0,.done⟩
      · exact False.elim (a.not_two (if_neg l))

theorem run_iff (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (det : P.guesses = 0) :
    Has (rules A d P t C) x (saved A d x m 0) w ↔
      P.language m (window m x) ∧ w = [] := by
  constructor
  · rintro ⟨_,z⟩
    obtain ⟨e,u,h⟩ := backward le sz room g z
    exact ⟨⟨u,(counted ..).mpr h⟩,e⟩
  · rintro ⟨⟨u,h⟩,rfl⟩
    obtain ⟨_,z⟩ := (counted P (window m x) u).mp h
    exact forward le sz room g det z

end FirstBatch.VI.Store
