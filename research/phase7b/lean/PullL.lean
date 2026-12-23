import CopyProjection

namespace Phase7B.Copy
open Uniform Order Probe

theorem length_item (d : Nat) : Length (stretch d) :=
  (len.add (Num.k 2)).pow (d+3)

def query (d n j : Nat) := if j<stretch d n then j%(n+2) else n

theorem real_bit (d : Nat) {n} (x : Tape n) (j : Nat) :
    bits x (query d n j)=bits (tape d x) j := by
  by_cases h : j<stretch d n
  · rw [query,if_pos h]
    simp only [bits,tape,dif_pos h]
  · simp [query,h,bits]

def translate (d : Nat) (P : Program) (a : Term) (e : Env) : Action :=
  let m := stretch d e.length
  let v := regs m e.here e.choice
  if e.here<P.cap m ∧ e.choice<P.branching m then
    ⟨query d e.length (a.eval v),fun b => (if b then P.yes else P.no).eval v⟩
  else skip e.length 2

theorem construct (d : Nat) (P : Program) (a : Term) : Inst (translate d P a) := by
  have k := length_item d
  have e := Well.regs k state guess
  have u := e.eval a
  have z := (state.lt (Num.cap P k)).meet (guess.lt (Num.branching P k))
  unfold translate
  exact Inst.pick z ⟨(u.lt k).pick (u.mod (len.add (Num.k 2))) len,
    fun b => e.eval (if b then P.yes else P.no)⟩ (Inst.skip len (Num.k 2))

variable {n d q v k : Nat} {x : Tape n} {P : Program} {a : Term} {C D : Nat → Nat}

theorem jump_eq (g : P.guard=.read a) (hq : q<P.cap (stretch d n)) (hv : v<P.branching (stretch d n)) :
    (flat C D (translate d P a)).jump x q v = (ordinary P).jump (tape d x) q v := by
  simp only [flat,translate,regs,hq,hv,true_and,if_true,Action.to,real_bit,ordinary,g,Formula.eval]

theorem push_rule {r} (g : P.guard=.read a) (hc : P.cap (stretch d n) ≤ C n)
    (hd : P.branching (stretch d n) ≤ D n)
    (p : Goes (ordinary P) (tape d x) k q r) :
    ∃ t, Goes (flat C D (translate d P a)) x k q t := by
  induction p with
  | done => exact ⟨_,.done⟩
  | @go i s w t u l h _ ih =>
    obtain ⟨t',z⟩ := ih
    rw [←jump_eq (C:=C) (D:=D) g u h] at z
    exact ⟨_,Goes.go (v:=w) (Nat.lt_of_lt_of_le u hc) l (Nat.lt_of_lt_of_le h hd) z⟩

theorem pull_rule {t} (g : P.guard=.read a)
    (p : Goes (flat C D (translate d P a)) x k q t) :
    ∃ r, Goes (ordinary P) (tape d x) k q r := by
  induction p with
  | done => exact ⟨_,.done⟩
  | @go i s w t _ l _ h ih =>
    have ok : s<P.cap (stretch d n) ∧ w<P.branching (stretch d n) := by
      apply Classical.byContradiction
      intro bad
      apply h.not_two
      simp only [flat,translate,regs,if_neg bad,skip,Action.to]
    obtain ⟨r,b⟩ := ih
    rw [jump_eq g ok.1 ok.2] at b
    exact ⟨_,Goes.go (v:=w) ok.1 l ok.2 b⟩

theorem inverse_L (d : Nat) {f} (h : L f) : L (pullback d f) := by
  obtain ⟨A,det,rfl⟩ := h
  obtain ⟨P,⟨a,g⟩,w,e⟩ := single_probe A
  obtain ⟨u,v,k,c,b⟩ := (length_item d).sizes P
  obtain ⟨B,_,_,p,z⟩ := write_program (construct d P a) u v
  refine ⟨B,p.trans (k (w.trans det)),?_⟩
  funext n x
  apply propext
  change B.language n x ↔ A.language (stretch d n) (tape d x)
  rw [Success.language,Success.language]
  constructor
  · rintro ⟨t,y⟩
    rw [counted,z] at y
    obtain ⟨s,o⟩ := pull_rule g y.choose_spec
    exact ⟨s,(e _ _).mp ((counted ..).mpr ⟨_,o⟩)⟩
  · rintro ⟨s,o⟩
    obtain ⟨j,q⟩ := (counted ..).mp ((e _ _).mpr o)
    obtain ⟨t,y⟩ := push_rule (C:=fun m => (m+2)^(u+2)) (D:=fun m => (m+2)^v) g (c n) (b n) q
    exact ⟨t,by rw [counted,z]; exact ⟨j,y⟩⟩

theorem comparison (M : ClassOf) (low : Sub OnePass M) (hi : Sub M NL) :
    Sub M L ↔ L=NL := by
  constructor
  · intro z
    funext f
    apply propext
    refine ⟨subset_L,?_⟩
    intro h
    obtain ⟨j,g,b,rfl⟩ := representation h
    exact inverse_L j (z _ (low _ b))
  · intro e
    rw [e]
    exact hi

theorem limited_vs_L (k : Nat → Nat) : Sub (Limited k) L ↔ L=NL :=
  comparison _ (fun f h => limited_mono (fun _ => 0) k (fun _ => Nat.zero_le _) _ (below_RO f h))
    (fun _ => subset_NL k)

#print axioms inverse_L
#print axioms limited_vs_L
end Phase7B.Copy
