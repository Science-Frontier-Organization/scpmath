import FirstBatch.VI.Length

/-! Silent length precomputation followed by single-probe simulation.
States below zone store the loop state. Above it, Euclidean division
recovers both the virtual length and the old program counter. -/
namespace FirstBatch.VI.Sim
open Phase7B Phase7B.Uniform Phase7B.Probe

def pre (s : Nat) : Nat := if s=0 then 0 else s+2
def zone (A : Loop) (n : Nat) := A.space n + 3
def base (d n : Nat) := (n+2)^d+1

def addr (A : Loop) (d n m q : Nat) :=
  if q=1 then 1 else if q=2 then 2 else zone A n + (base d n * q + m)

variable {A : Loop} {d n m q s v : Nat} {P : Program} {t : Term}

theorem pre_live (s : Nat) : live (pre s) := by
  unfold pre live
  split <;> omega

theorem addr_live (A : Loop) (d n m q) : live (addr A d n m q) ↔ live q := by
  unfold addr live zone
  split
  · omega
  · split <;> omega

theorem addr_one (A : Loop) (d n m q) : addr A d n m q=1 ↔ q=1 := by
  unfold addr zone
  split
  · omega
  · split <;> omega

theorem addr_term {a b c : Env → Nat} (A : Loop) (d) (ha : Num a) (hb : Num b) (hc : Num c) :
    Num (fun e => addr A d (a e) (b e) (c e)) := by
  have z := ((ha.add (Num.k 2)).pow A.exponent).add (Num.k 3)
  have u := ((ha.add (Num.k 2)).pow d).add (Num.k 1)
  exact (hc.eq (Num.k 1)).pick (Num.k 1) ((hc.eq (Num.k 2)).pick (Num.k 2)
    (z.add ((u.mul hc).add hb)))

def warm (A : Loop) (d n s : Nat) :=
  if A.test n s = 0 then addr A d n (A.out n s) 0 else pre (A.move n s)

def act (A : Loop) (d : Nat) (P : Program) (t : Term) (e : Env) : Action :=
  if e.here < zone A e.length then skip e.length (warm A d e.length (e.here-2))
  else
    let z := e.here - zone A e.length
    let m := z % base d e.length
    let q := z / base d e.length
    (mapped P t (fun _ => m) (regs e.length q e.choice)).map (addr A d e.length m)

theorem compiled (A : Loop) (d : Nat) (P : Program) (t : Term) : Inst (act A d P t) := by
  have z := (A.space_term).add (Num.k 3)
  have b := ((len.add (Num.k 2)).pow d).add (Num.k 1)
  have sub := state.sub (Num.k 2)
  have mov := A.move_term len sub
  have warmCode : Num (fun e => warm A d e.length (e.here-2)) :=
    ((A.test_term len sub).eq (Num.k 0)).pick
      (addr_term A d len (A.out_term len sub) (Num.k 0))
      ((mov.eq (Num.k 0)).pick (Num.k 0) (mov.add (Num.k 2)))
  have m := (state.sub z).mod b
  have q := (state.sub z).div b
  have he := Well.regs m q guess
  have i := he.eval t
  have valid := (q.lt (Num.cap P m)).meet (guess.lt (Num.branching P m))
  unfold act
  apply Inst.pick (state.lt z) (Inst.skip len warmCode)
  apply Inst.map
  · apply Inst.pick valid
    · exact ⟨(i.lt m).pick i len,fun v => he.eval (if v then P.yes else P.no)⟩
    · exact Inst.skip len (Num.k 2)
  · exact fun h => addr_term A d len m h

theorem pre_action (hs : s < A.space n) :
    act A d P t (regs n (pre s) v) = skip n (warm A d n s) := by
  have h : pre s < zone A n := by unfold pre zone; split <;> omega
  have a : pre s-2=s := by unfold pre; split <;> omega
  simp only [act,regs,if_pos h,a]

theorem sim_action (hm : m < base d n) (liveq : live q) :
    act A d P t (regs n (addr A d n m q) v) =
    (mapped P t (fun _ => m) (regs n q v)).map (addr A d n m) := by
  have h : addr A d n m q = zone A n + (base d n*q + m) := by
    rw [addr,if_neg liveq.1,if_neg liveq.2]
  have big : ¬addr A d n m q < zone A n := by omega
  have eq : addr A d n m q - zone A n = base d n*q + m := by omega
  have pos : 0 < base d n := Nat.succ_pos _
  simp only [act,regs,if_neg big,eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hm,
    Nat.mul_add_div pos,Nat.div_eq_of_lt hm,Nat.add_zero]

def peak (A : Loop) (d : Nat) (P : Program) (n : Nat) :=
  zone A n + (base d n * P.cap (base d n) + base d n)

theorem sizes (A : Loop) (d : Nat) (P : Program) :
    ∃ u g, (P.guesses=0 → g=0) ∧
    (∀ n, peak A d P n ≤ (n+2)^(u+2)) ∧ (∀ n, P.branching (base d n) ≤ (n+2)^g) := by
  have baseTerm : Length (base d) := ((len.add (Num.k 2)).pow d).add (Num.k 1)
  have z : Length (zone A) := A.space_term.add (Num.k 3)
  have b : Length (peak A d P) := z.add ((baseTerm.mul (Num.cap P baseTerm)).add baseTerm)
  obtain ⟨u,h⟩ := b.poly
  obtain ⟨_,g,det,_,bound⟩ := baseTerm.sizes P
  exact ⟨u,g,det,fun n => Nat.le_trans (h n) (Nat.pow_le_pow_right (by omega) (by omega)),bound⟩

theorem addr_bound (hm : m < base d n) (hq : q < P.cap m) :
    addr A d n m q < peak A d P n := by
  have h : q ≤ P.cap (base d n) :=
    Nat.le_trans (Nat.le_of_lt hq) (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.add_lt_add_right hm 2)) _)
  have := Nat.mul_le_mul_left (base d n) h
  unfold addr peak zone
  split
  · omega
  · split <;> omega

variable {C D : Nat → Nat} {x : Tape n}

def rules (A : Loop) (d : Nat) (P : Program) (t : Term) (C D : Nat → Nat) :=
  flat C D (act A d P t)

theorem transition (hm : m < base d n) (liveq : live q) (g : P.guard=.read t)
    (hq : q<P.cap m) (hv : v<P.branching m) :
    (rules A d P t C D).reads n (addr A d n m q) v = retape n ((ordinary P).reads m q v) ∧
    (rules A d P t C D).jump x (addr A d n m q) v = addr A d n m ((ordinary P).jump (window m x) q v) := by
  have a := mapped_ok (x:=x) (C:=C) (D:=D) (K:=fun _ => m) g hq hv
  simp only [rules,flat,sim_action hm liveq,Action.map,Action.to]
  exact ⟨a.1,congrArg (addr A d n m) a.2⟩

theorem invalid (hm : m < base d n) (liveq : live q) (h : ¬ (q<P.cap m ∧ v<P.branching m)) :
    (rules A d P t C D).jump x (addr A d n m q) v = 2 := by
  have a := mapped_invalid (x:=x) (t:=t) (C:=C) (D:=D) (K:=fun _ => m) h
  simp only [rules,flat,sim_action hm liveq,Action.map,Action.to]
  exact congrArg (addr A d n m) a

#print axioms compiled
#print axioms transition
end FirstBatch.VI.Sim
