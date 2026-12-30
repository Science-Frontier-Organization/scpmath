import FirstBatch.VI.DetStore

/-! # VI §6.5 — the finite program for prefix storage and internal simulation. -/

namespace FirstBatch.VI.Store
open Phase7B Phase7B.Uniform Phase7B.Probe

/-- One input query per loading round, then a silent jump to the old
initial state. The exponent register is maintained by doubling. -/
def loadStep (A : Loop) (d n m z j p : Nat) : Action :=
  if j < m then ⟨j,fun b => load A d n m (z+p*b.toNat) (j+1) (p*2)⟩
  else Probe.skip n (entry A d n m z 0)

def target (P : Program) (e : Env) (b : Bool) :=
  if b then P.yes.eval e else P.no.eval e

/-- All simulation steps submit the silent address n. In particular an
invalid virtual address returns false but consumes no input. -/
def runStep (A : Loop) (d : Nat) (P : Program) (t : Term)
    (n m z q j p : Nat) : Action :=
  let e := regs m q 0
  let a := t.eval e
  if q < P.cap m then
    if j < min a m then Probe.skip n (run A d n m z q (j+1) (p*2))
    else Probe.skip n (entry A d n m z (target P e (savedBit m z a p)))
  else Probe.skip n 2

def frameStep (A : Loop) (d : Nat) (P : Program) (t : Term)
    (n m z u j p : Nat) : Action :=
  if u = 0 then loadStep A d n m z j p
  else runStep A d P t n m z (u-1) j p

def startStep (A : Loop) (d n s : Nat) :=
  if A.test n s = 0 then load A d n (A.out n s) 0 0 1 else Sim.pre (A.move n s)

def act (A : Loop) (d : Nat) (P : Program) (t : Term) (e : Env) : Action :=
  let n := e.length
  let y := e.here
  if y < Sim.zone A n then Probe.skip n (startStep A d n (y - 2))
  else
    let b := radix d n
    let r := y - Sim.zone A n
    let r₁ := r / b
    let r₂ := r₁ / b
    let r₃ := r₂ / b
    frameStep A d P t n (r%b) (r₁%b) (r₃/b) (r₂%b) (r₃%b)

def rules (A : Loop) (d : Nat) (P : Program) (t : Term) (C : Nat → Nat) :=
  flat C (fun _ => 1) (act A d P t)

section Syntax
variable {m z u j p a q : Env → Nat} {e : Env → Env} {b : Env → Bool}

theorem slot_term (A : Loop) (d : Nat) (hm : Num m) (hz : Num z) (hu : Num u)
    (hj : Num j) (hp : Num p) :
    Num (fun e => slot A d e.length (m e) (z e) (u e) (j e) (p e)) := by
  have s := (A.space_term).add (Num.k 3)
  have b : Length (radix d) := (((len.add (Num.k 2)).pow d).add len).add (Num.k 1)
  exact s.add ((b.mul ((b.mul ((b.mul ((b.mul hu).add hp)).add hj)).add hz)).add hm)

theorem entry_term (A : Loop) (d : Nat) (hm : Num m) (hz : Num z) (hq : Num q) :
    Num (fun e => entry A d e.length (m e) (z e) (q e)) :=
  hq.active.pick (slot_term A d hm hz (hq.add (Num.k 1)) (Num.k 0) (Num.k 1)) hq

theorem bit_term (hm : Num m) (hz : Num z) (ha : Num a) (hp : Num p) :
    Bit (fun e => savedBit (m e) (z e) (a e) (p e)) := by
  have cond := (ha.lt hm).meet (((hz.div hp).mod (Num.k 2)).eq (Num.k 1))
  apply cond.equiv
  intro e
  simp [savedBit]

theorem target_term (P : Program) (he : Well e) (hb : Bit b) :
    Num (fun x => target P (e x) (b x)) :=
  hb.pick (he.eval P.yes) (he.eval P.no)

theorem load_fixed (A : Loop) (d : Nat) (hm : Num m) (hz : Num z)
    (hj : Num j) (hp : Num p) :
    Inst (fun e => loadStep A d e.length (m e) (z e) (j e) (p e)) := by
  unfold loadStep
  apply Inst.pick (hj.lt hm) _ (Inst.skip len (entry_term A d hm hz (Num.k 0)))
  exact ⟨hj,fun b => slot_term A d hm (hz.add (hp.mul (Num.k b.toNat))) (Num.k 0)
    (hj.add (Num.k 1)) (hp.mul (Num.k 2))⟩

theorem run_fixed (A : Loop) (d : Nat) (P : Program) (t : Term) (hm : Num m)
    (hz : Num z) (hq : Num q) (hj : Num j) (hp : Num p) :
    Inst (fun e => runStep A d P t e.length (m e) (z e) (q e) (j e) (p e)) := by
  have env := Well.regs hm hq (Num.k 0)
  have a := env.eval t
  have b := bit_term hm hz a hp
  unfold runStep
  apply Inst.pick (hq.lt (Num.cap P hm)) _ (Inst.skip len (Num.k 2))
  apply Inst.pick (hj.lt (a.min hm))
  · exact Inst.skip len (slot_term A d hm hz (hq.add (Num.k 1))
      (hj.add (Num.k 1)) (hp.mul (Num.k 2)))
  · exact Inst.skip len (entry_term A d hm hz (target_term P env b))

theorem frame_fixed (A : Loop) (d : Nat) (P : Program) (t : Term) (hm : Num m)
    (hz : Num z) (hu : Num u) (hj : Num j) (hp : Num p) :
    Inst (fun e => frameStep A d P t e.length (m e) (z e) (u e) (j e) (p e)) :=
  Inst.pick (hu.eq (Num.k 0)) (load_fixed A d hm hz hj hp)
    (run_fixed A d P t hm hz (hu.sub (Num.k 1)) hj hp)

theorem compiled (A : Loop) (d : Nat) (P : Program) (t : Term) : Inst (act A d P t) := by
  have s := (A.space_term).add (Num.k 3)
  have sub := state.sub (Num.k 2)
  have mov := A.move_term len sub
  have warm : Num (fun e => startStep A d e.length (e.here-2)) :=
    ((A.test_term len sub).eq (Num.k 0)).pick
      (slot_term A d (A.out_term len sub) (Num.k 0) (Num.k 0) (Num.k 0) (Num.k 1))
      ((mov.eq (Num.k 0)).pick (Num.k 0) (mov.add (Num.k 2)))
  have b : Length (radix d) := (((len.add (Num.k 2)).pow d).add len).add (Num.k 1)
  have r := state.sub s
  have r₁ := r.div b
  have r₂ := r₁.div b
  have r₃ := r₂.div b
  exact Inst.pick (state.lt s) (Inst.skip len warm)
    (frame_fixed A d P t (r.mod b) (r₁.mod b) (r₃.div b) (r₂.mod b) (r₃.mod b))

end Syntax

variable {n m z u j p q d s : Nat} {A : Loop} {P : Program} {t : Term}
  {C : Nat → Nat} {x : Tape n} {w : List (Fin n)}

theorem frame_eval (hm : m < radix d n) (hz : z < radix d n)
    (hj : j < radix d n) (hp : p < radix d n) (u v) :
    act A d P t (regs n (slot A d n m z u j p) v) = frameStep A d P t n m z u j p := by
  have bound : ¬ slot A d n m z u j p < Sim.zone A n :=
    Nat.not_lt.mpr (Nat.le_add_right ..)
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  simp only [act,regs,if_neg bound]
  simp only [slot,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hp,
    Nat.mul_add_div pos,Nat.div_eq_of_lt hm,Nat.div_eq_of_lt hz,
    Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hp,Nat.add_zero]

theorem load_eval (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (hj : j ≤ m) (v) :
    act A d P t (regs n (load A d n m (packed x j) j (2^j)) v) =
      loadStep A d n m (packed x j) j (2^j) := by
  have mn := Nat.lt_of_le_of_lt le (radix_size d n).1
  have jp := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    (Nat.lt_of_le_of_lt sz (radix_size d n).2)
  exact frame_eval mn (Nat.lt_trans (packed_lt ..) jp) (Nat.lt_of_le_of_lt hj mn) jp 0 v

theorem run_eval (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (hj : j ≤ m) (q v) :
    act A d P t (regs n (run A d n m (packed x m) q j (2^j)) v) =
      runStep A d P t n m (packed x m) q j (2^j) := by
  have mn := Nat.lt_of_le_of_lt le (radix_size d n).1
  have mp := Nat.lt_of_le_of_lt sz (radix_size d n).2
  exact frame_eval mn (Nat.lt_trans (packed_lt ..) mp) (Nat.lt_of_le_of_lt hj mn)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) mp) (q+1) v

theorem pre_eval (hs : s < A.space n) (v) :
    act A d P t (regs n (Sim.pre s) v) = Probe.skip n (startStep A d n s) := by
  have h : Sim.pre s < Sim.zone A n := by unfold Sim.pre Sim.zone; split <;> omega
  have a : Sim.pre s - 2 = s := by unfold Sim.pre; split <;> omega
  simp only [act,regs,if_pos h,a]

theorem startup (r : A.Run n s m) (hc : peak A d P n ≤ C n) :
    Has (rules A d P t C) x (Sim.pre s) w ↔
      Has (rules A d P t C) x (load A d n m 0 0 1) w := by
  have next (s) (hs : s < A.space n) :
      Has (rules A d P t C) x (Sim.pre s) w ↔
      Has (rules A d P t C) x (startStep A d n s) w := by
    have h : Sim.pre s < C n := by
      apply Nat.lt_of_lt_of_le _ hc
      unfold Sim.pre peak Sim.zone
      split <;> omega
    apply Sim.silent (R:=rules A d P t C) (n:=n) h (Sim.pre_live _) (by decide : 0 < 1)
    · intro v
      simp only [rules,flat,pre_eval hs,Probe.skip,no_ask]
    · intro v
      simp only [rules,flat,pre_eval hs,Probe.skip,Action.to]
  induction r with
  | stop hs ht => rw [next _ hs,startStep,if_pos ht]
  | step hs ht _ ih => rw [next _ hs,startStep,if_neg ht]; exact ih

end FirstBatch.VI.Store
