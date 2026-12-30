import FirstBatch.VI.DetPatch
import Ordered

/-!
# VI, §7.1 — buffering a cell across repeated visits

The compiler works for arbitrary uniform programs. A cache holds either
the last queried address and its bit, or the sentinel n when empty.
A silent step does not lose a cached bit. Every accepted trace maps to
the trace with consecutive duplicates merged, and conversely every
accepted trace of the compiled machine has such a preimage.
-/

namespace FirstBatch.VI.Buffer
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Order

variable {n i j q v k : Nat} {P : Program} {t : Term}
  {C : Nat → Nat} {x : Tape n} {w : List (Fin n)}

def trim (i : Nat) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: w => if a.val = i then trim a.val w else a :: trim a.val w

def update (n i j : Nat) := if j < n then j else i

theorem update_le (hi : i ≤ n) (j) : update n i j ≤ n := by
  unfold update
  split <;> omega

theorem trim_ask (i j : Nat) (w : List (Fin n)) :
    trim i (ask n j ++ w) = ask n (if j = i then n else j) ++ trim (update n i j) w := by
  by_cases e : j = i
  · subst j
    by_cases h : i < n <;> simp [ask,trim,update,h]
  · by_cases h : j < n <;> simp [ask,trim,update,h,e]

def ordered (w : List (Fin n)) := w.Pairwise (fun a b => a.val ≤ b.val)

theorem trim_sub (i : Nat) (w : List (Fin n)) : trim i w ⊆ w := by
  induction w generalizing i with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro b h
    rw [trim] at h
    split at h
    · exact List.mem_cons.mpr (.inr (ih _ h))
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun g => ih a.val g))

theorem trim_lower (h : ordered w) (lo : ∀ a ∈ w, i ≤ a.val) {b} (g : b ∈ trim i w) :
    i < b.val := by
  induction w generalizing i with
  | nil => cases g
  | cons a w ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp h
    rw [trim] at g
    split at g
    · next e =>
      subst i
      exact ih h₁ h₀ g
    · next ne =>
      have l : i < a.val := Nat.lt_of_le_of_ne (lo _ (List.mem_cons_self ..)) (Ne.symm ne)
      rcases List.mem_cons.mp g with rfl|g
      · exact l
      · exact Nat.lt_of_lt_of_le l (h₀ _ (trim_sub _ _ g))

theorem trim_increasing (h : ordered w) (i : Nat) : Increasing (trim i w) := by
  induction w generalizing i with
  | nil => exact List.Pairwise.nil
  | cons a w ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp h
    rw [trim]
    split
    · exact ih h₁ _
    · exact List.pairwise_cons.mpr ⟨fun _ g => trim_lower h₁ h₀ g,ih h₁ _⟩

/-- On an invalid probe the old guard evaluates to false, and no bit
is consumed. On a hit the current bit is already in the register. -/
def round (P : Program) (t : Term) (n i : Nat) (b : Bool) (q v : Nat) : Action :=
  let e := regs n q v
  let j := t.eval e
  if q < P.cap n then
    if j < n then
      if j = i then Probe.skip n (box n i b ((if b then P.yes else P.no).eval e))
      else ⟨j,fun a => box n j a ((if a then P.yes else P.no).eval e)⟩
    else Probe.skip n (box n i b (P.no.eval e))
  else Probe.skip n 2

def act (P : Program) (t : Term) (e : Env) : Action :=
  let n := e.length
  let r := e.here
  if r < 3 then Probe.skip n (box n n false 0)
  else round P t n (((r-3)/2)%(n+1)) (decide ((r-3)%2=1)) (((r-3)/2)/(n+1)) e.choice

theorem at_frame (hi : i ≤ n) (b : Bool) (l : live q) (v) :
    act P t (regs n (box n i b q) v) = round P t n i b q v := by
  rw [box,if_pos l]
  have h : ¬frame n i b q < 3 := by unfold frame; omega
  have u : (frame n i b q-3)/2=(n+1)*q+i := by cases b <;> simp [frame]; omega
  have w : decide ((frame n i b q-3)%2=1)=b := by cases b <;> simp [frame]; omega
  have le : i<n+1 := Nat.lt_succ_of_le hi
  simp only [act,regs,if_neg h,u,w,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt le,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt le]

theorem round_fixed {a r : Env → Nat} {b : Env → Bool}
    (P : Program) (t : Term) (i : Num a) (hb : Bit b) (s : Num r) :
    Inst (fun e => round P t e.length (a e) (b e) (r e) e.choice) := by
  have env := Well.regs len s guess
  have j := env.eval t
  unfold round
  apply Inst.pick (s.lt (Num.cap P len)) _ (Inst.skip len (Num.k 2))
  apply Inst.pick (j.lt len) _ (Inst.skip len (Num.box len i hb (env.eval P.no)))
  apply Inst.pick (j.eq i)
  · apply Inst.skip len
    apply Num.box len i hb
    obtain ⟨u,h⟩ := hb.pick (env.eval P.yes) (env.eval P.no)
    exact ⟨u,fun e => by rw [h]; cases h' : b e <;> simp [h']⟩
  · exact ⟨j,fun c => Num.box len j (Bit.k c) (env.eval (if c then P.yes else P.no))⟩

theorem compiled (P : Program) (t : Term) : Inst (act P t) := by
  have p := (state.sub (Num.k 3)).div (Num.k 2)
  have i := p.mod (len.add (Num.k 1))
  have b := (((state.sub (Num.k 3)).mod (Num.k 2)).eq (Num.k 1)).dec
  have q := p.div (len.add (Num.k 1))
  exact Inst.pick (state.lt (Num.k 3))
    (Inst.skip len (Num.box len len (Bit.k false) (Num.k 0))) (round_fixed P t i b q)

def rules (P : Program) (t : Term) (C : Nat → Nat) := flat C P.branching (act P t)

theorem valid (guard : P.guard = .read t) (hi : i ≤ n) (l : live q)
    (hq : q < P.cap n) (v : Nat) :
    let s := box n i (bits x i) q
    let j := t.eval (regs n q v)
    let a := update n i j
    (rules P t C).reads n s v = ask n (if j=i then n else j) ∧
    (rules P t C).jump x s v = box n a (bits x a) ((ordinary P).jump x q v) := by
  simp only [rules,flat,at_frame hi _ l,round,if_pos hq,ordinary,guard,Formula.eval,Action.to,update]
  by_cases h : t.eval (regs n q v) < n
  · by_cases e : t.eval (regs n q v) = i
    · rw [if_pos h]
      simp [e,Probe.skip]
    · simp [h,e]
  · have a : bits x (t.eval (regs n q v)) = false := dif_neg h
    by_cases e : t.eval (regs n q v) = i <;>
      simp only [if_neg h,Probe.skip,a,ask,dif_neg h]
    · simp [e]
    · simp [e,h]

theorem invalid (hi : i ≤ n) (l : live q) (h : ¬ q < P.cap n) :
    (rules P t C).jump x (box n i (bits x i) q) v = 2 := by
  simp only [rules,flat,at_frame hi _ l,round,if_neg h,Probe.skip,Action.to]

theorem forward (room : ceiling P n ≤ C n) (g : P.guard=.read t) (hi : i ≤ n)
    (p : Goes (ordinary P) x k q w) :
    Goes (rules P t C) x k (box n i (bits x i) q) (trim i w) := by
  induction p generalizing i with
  | done =>
    rw [box_yes]
    exact .done
  | @go k q v u hq l hv _ ih =>
    obtain ⟨a,b⟩ := valid (C:=C) (x:=x) g hi l hq v
    have sz := Nat.lt_of_lt_of_le (box_fits (P:=P) hi hq l (bits x i)) room
    have r : (ordinary P).reads n q v = ask n (t.eval (regs n q v)) := by
      simp only [ordinary,g,Formula.queries]
    rw [r,trim_ask,←a]
    exact .go sz ((box_live ..).mpr l) hv (by rw [b]; exact ih (update_le hi _))

theorem backward (g : P.guard=.read t) (hi : i ≤ n)
    (p : Goes (rules P t C) x k (box n i (bits x i) q) w) :
    ∃ u, Goes (ordinary P) x k q u ∧ w = trim i u := by
  induction k generalizing q i w with
  | zero =>
    generalize e : box n i (bits x i) q = a at p
    cases p
    rw [(box_one ..).mp e]
    exact ⟨[],.done,rfl⟩
  | succ k ih =>
    cases p with
    | @go _ _ v u _ l hv z =>
      have a := (box_live ..).mp l
      have ok : q < P.cap n := Classical.byContradiction fun no => z.not_two (invalid hi a no)
      obtain ⟨p,b⟩ := valid (C:=C) (x:=x) g hi a ok v
      rw [b] at z
      obtain ⟨r,h,e⟩ := ih (update_le hi _) z
      have eq : (ordinary P).reads n q v = ask n (t.eval (regs n q v)) := by
        simp only [ordinary,g,Formula.queries]
      exact ⟨_,Goes.go (v:=v) ok a hv h,by rw [eq,trim_ask,p,e]⟩

theorem start (room : ceiling P n ≤ C n) :
    Has (rules P t C) x 0 w ↔ Has (rules P t C) x (box n n (bits x n) 0) w := by
  have s : 0 < C n := Nat.lt_of_lt_of_le (Nat.succ_pos _) room
  apply Sim.silent (R:=rules P t C) (n:=n) s init_live
    (Nat.pow_pos (by omega : 0 < n+2))
  · intro v
    simp [rules,flat,act,regs,Probe.skip]
  · intro v
    simp [rules,flat,act,regs,Probe.skip,Action.to]

theorem buffer (P : Program) :
    ∃ A : Program, Single A ∧ A.guesses=P.guesses ∧ ∀ {n} (x : Tape n) (t),
      Success A x t ↔ ∃ r, Success P x r ∧ t = trim n r := by
  obtain ⟨B,⟨a,g⟩,d,b⟩ := single_probe P
  obtain ⟨u,hu⟩ := ceiling_poly B
  obtain ⟨A,one,_,e,v⟩ := write_program (compiled B a) u B.guesses
  refine ⟨A,one,e.trans d,?_⟩
  intro n x t
  let C := fun m : Nat => (m+2)^(u+2)
  have h : ceiling B n ≤ C n :=
    Nat.le_trans (hu n) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [counted,v]
  change Has (rules B a C) x 0 t ↔ _
  rw [start h]
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨r,u,j⟩ := backward g (Nat.le_refl n) w
    exact ⟨r,(b x r).mp ((counted ..).mpr ⟨_,u⟩),j⟩
  · rintro ⟨r,w,rfl⟩
    obtain ⟨_,z⟩ := (counted ..).mp ((b x r).mpr w)
    exact ⟨_,forward h g (Nat.le_refl n) z⟩

/-- Even a weakly increasing witness on each positive input suffices. -/
def WeakOrder : ClassOf := fun f => ∃ P : Program, P.language = f ∧
  ∀ n (x : Tape n), P.language n x → ∃ t, Success P x t ∧ ordered t

theorem weak_to_onePass : Phase7B.Sub WeakOrder OnePass := by
  rintro f ⟨P,rfl,h⟩
  obtain ⟨A,_,_,e⟩ := buffer P
  have eq : A.language = P.language := by
    funext n x
    apply propext
    rw [Success.language,Success.language]
    exact ⟨fun ⟨t,h⟩ => let ⟨r,a,_⟩ := (e x t).mp h; ⟨r,a⟩,
      fun ⟨r,a⟩ => ⟨_,(e x _).mpr ⟨r,a,rfl⟩⟩⟩
  refine ⟨A,eq,?_⟩
  intro n x hx
  obtain ⟨r,a,g⟩ := h n x (eq ▸ hx)
  exact ⟨_,(e x _).mpr ⟨r,a,rfl⟩,trim_increasing g _⟩

#print axioms buffer
#print axioms weak_to_onePass
end FirstBatch.VI.Buffer
