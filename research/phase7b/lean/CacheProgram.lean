import SavedAddress

namespace Phase7B.Probe
open Uniform

def first (n v : Nat) : Action :=
  let i := v%(n+1)
  ⟨i,fun b => box n i b 0⟩

def laterOp (P : Program) (t : Term) (n i : Nat) (b : Bool) (q v : Nat) : Action :=
  let e := regs n q v
  let j := t.eval e
  if q<P.cap n ∧ v<P.branching n then
    ⟨if j=i then n else j,fun a =>
      let c := if j=i then b else a
      box n i b ((if c then P.yes else P.no).eval e)⟩
  else skip n 2

def cachedAct (P : Program) (t : Term) (e : Env) : Action :=
  let n := e.length
  let r := e.here
  if r<3 then first n e.choice
  else laterOp P t n (((r-3)/2)%(n+1)) (decide ((r-3)%2=1)) (((r-3)/2)/(n+1)) e.choice

variable {n q v i : Nat} {t : Term} {P : Program}

theorem cached_first (P : Program) (t : Term) (n v) :
    cachedAct P t (regs n 0 v)=first n v := by simp [cachedAct,regs]

theorem cached_later (P : Program) (t : Term) (hi : i≤n) (b : Bool) (l : live q) (v) :
    cachedAct P t (regs n (box n i b q) v) = laterOp P t n i b q v := by
  rw [box,if_pos l]
  have h : ¬frame n i b q < 3 := by unfold frame; omega
  have u : (frame n i b q-3)/2=(n+1)*q+i := by cases b <;> simp [frame] <;> omega
  have w : decide ((frame n i b q-3)%2=1)=b := by cases b <;> simp [frame] <;> omega
  have le : i<n+1 := Nat.lt_succ_of_le hi
  simp only [cachedAct,regs,if_neg h,u,w,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt le,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt le]

variable {a d u z : Env → Nat} {b : Env → Bool}

theorem Num.box (N : Num a) (j : Num d) (s : Bit b) (r : Num u) :
    Num (fun e => Probe.box (a e) (d e) (b e) (u e)) :=
  r.active.pick (Num.frame N j s r) r

theorem first_fixed : Inst (fun e => first e.length e.choice) := by
  have j := guess.mod (len.add (Num.k 1))
  exact ⟨j,fun a => Num.box len j (Bit.k a) (Num.k 0)⟩

theorem later_fixed (P : Program) (t : Term) (i : Num d) (hb : Bit b) (q : Num u) :
    Inst (fun e => laterOp P t e.length (d e) (b e) (u e) e.choice) := by
  have he := Well.regs len q guess
  have valid := (q.lt (Num.cap P len)).meet (guess.lt (Num.branching P len))
  have read := he.eval t
  have same := read.eq i
  unfold laterOp
  apply Inst.pick valid _ (Inst.skip len (Num.k 2))
  refine ⟨same.pick len read,fun a => Num.box len i hb ?_⟩
  have m := same.pick (hb.pick (he.eval P.yes) (he.eval P.no))
    (he.eval (if a then P.yes else P.no))
  obtain ⟨w,hw⟩ := m
  refine ⟨w,fun e => ?_⟩
  rw [hw]
  by_cases l : t.eval (regs e.length (u e) e.choice)=d e <;> cases h : b e <;> simp [l,h]

theorem cache_fixed (P : Program) (t : Term) : Inst (cachedAct P t) := by
  have p := (state.sub (Num.k 3)).div (Num.k 2)
  have i := p.mod (len.add (Num.k 1))
  have b := (((state.sub (Num.k 3)).mod (Num.k 2)).eq (Num.k 1)).dec
  have q := p.div (len.add (Num.k 1))
  exact Inst.pick (state.lt (Num.k 3)) first_fixed (later_fixed P t i b q)

def cacheRules (P : Program) (t : Term) (C : Nat → Nat) :=
  flat C (fun n => (n+2)^(P.guesses+1)) (cachedAct P t)

variable {C : Nat → Nat} {x : Tape n}

theorem cached_valid (hg : P.guard=.read t) (hi : i≤n) (l : live q)
    (hq : q<P.cap n) (hv : v<P.branching n) :
    let s := box n i (bits x i) q
    (cacheRules P t C).reads n s v=scrub i ((ordinary P).reads n q v) ∧
    (cacheRules P t C).jump x s v=box n i (bits x i) ((ordinary P).jump x q v) := by
  simp only [cacheRules,flat,cached_later _ _ hi _ l,laterOp,hq,hv,true_and,if_true,
    ordinary,hg,Formula.eval,Formula.queries,scrub_probe,Action.to]
  by_cases eq : t.eval (regs n q v)=i <;> simp [eq]

theorem cached_invalid (hi : i≤n) (l : live q) (bad : ¬ (q<P.cap n ∧ v<P.branching n)) :
    (cacheRules P t C).jump x (box n i (bits x i) q) v=2 := by
  simp only [cacheRules,flat,cached_later _ _ hi _ l,laterOp,if_neg bad,skip,Action.to]

#print axioms cache_fixed
#print axioms cached_valid
end Phase7B.Probe
