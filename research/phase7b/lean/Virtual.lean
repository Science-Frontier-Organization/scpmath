import Window

namespace Phase7B.Probe
open Uniform

def Length (K : Nat → Nat) := Num (fun e => K e.length)
variable {K : Nat → Nat} {P : Program} {n : Nat}

theorem Length.poly (h : Length K) : Poly K := by
  obtain ⟨t,a⟩ := h
  apply (t.limit_poly Poly.size).mono
  intro n
  have he : Term.Fits (regs n 0 0) n :=
    ⟨Nat.le_refl _,Nat.zero_le _,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  exact Nat.le_trans (Nat.le_of_eq (a (regs n 0 0)).symm) (t.bounded he)

theorem Length.sizes (h : Length K) (P : Program) :
    ∃ u g : Nat, (P.guesses=0 → g=0) ∧
    (∀ n, P.cap (K n) ≤ (n+2)^(u+2)) ∧ (∀ n, P.branching (K n) ≤ (n+2)^g) := by
  obtain ⟨u,a⟩ := Length.poly (K:=fun n => P.cap (K n)) (Num.cap P h)
  obtain ⟨g,b⟩ := Length.poly (K:=fun n => P.branching (K n)) (Num.branching P h)
  refine ⟨u,if P.guesses=0 then 0 else g,by intro he; rw [if_pos he],?_,?_⟩
  · exact fun n => Nat.le_trans (a n) (Nat.pow_le_pow_right (by omega) (by omega))
  · intro n
    by_cases w : P.guesses=0
    · simp [Program.branching,w]
    · rw [if_neg w]
      exact b n

def mapped (P : Program) (t : Term) (K : Nat → Nat) (e : Env) : Action :=
  let m := K e.length
  let v := regs m e.here e.choice
  let i := t.eval v
  if e.here<P.cap m ∧ e.choice<P.branching m then
    ⟨if i<m then i else e.length,fun b => (if b then P.yes else P.no).eval v⟩
  else skip e.length 2

theorem mapped_fixed (h : Length K) (P : Program) (t : Term) : Inst (mapped P t K) := by
  have he := Well.regs h state guess
  have i := he.eval t
  have a := (state.lt (Num.cap P h)).meet (guess.lt (Num.branching P h))
  have w : Inst (fun e =>
      let v := regs (K e.length) e.here e.choice
      let j := t.eval v
      ⟨if j<K e.length then j else e.length,fun b => (if b then P.yes else P.no).eval v⟩) :=
    ⟨(i.lt h).pick i len,fun b => he.eval (if b then P.yes else P.no)⟩
  exact Inst.pick a w (Inst.skip len (Num.k 2))

variable {t : Term} {C D : Nat → Nat} {q v : Nat} {x : Tape n}

def rebase (P : Program) (t : Term) (K C D : Nat → Nat) := flat C D (mapped P t K)
theorem mapped_ok (g : P.guard=.read t) (hq : q<P.cap (K n)) (hv : v<P.branching (K n)) :
    (rebase P t K C D).reads n q v = retape n ((ordinary P).reads (K n) q v) ∧
    (rebase P t K C D).jump x q v = (ordinary P).jump (window (K n) x) q v := by
  simp only [rebase,flat,mapped,regs,hq,hv,true_and,if_true,ordinary,g,
    Formula.queries,Formula.eval,Action.to,retape_one]
  have h (i : Nat) : bits x (if i<K n then i else n)=bits (window (K n) x) i := by
    by_cases hi : i<K n
    · rw [if_pos hi]
      simp only [bits,window,dif_pos hi]
    · simp [hi,bits]
  rw [h]

theorem mapped_invalid (h : ¬ (q<P.cap (K n) ∧ v<P.branching (K n))) :
    (rebase P t K C D).jump x q v=2 := by
  simp only [rebase,flat,mapped,regs,if_neg h,skip,Action.to]

#print axioms mapped_fixed
end Phase7B.Probe
