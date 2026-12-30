import FirstBatch.VI.DetTapeAction

/-! # VI. Exact deterministic simulation of an archival tape machine

The single branch has index zero. The code for a missing response has
no accepting continuation. -/

namespace FirstBatch.VI.DetTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Sweep

variable {A : Machine} {n v : ℕ} {x : Tape n} {q r : A.Config n}
  {s t : List (Fin n)}

variable {C : ℕ → ℕ} {i : ℕ}

def rules (A : Machine) (C : ℕ → ℕ) : Rules := flat C (fun _ => 1) (action A)

lemma prepend_move (hd : Deterministic A) (hc : A.bound n ≤ C n)
    (h : A.move x q r s) (p : Has (rules A C) x (A.code n r) t) :
    Has (rules A C) x (A.code n q) (s ++ t) := by
  obtain ⟨j,w⟩ := p
  obtain ⟨active,ha,hb⟩ := move_action hd h
  have hq : A.code n q < C n := Nat.lt_of_lt_of_le (A.code_fit ..) hc
  have hl := later (A.code_live _ _ active).1
  have step := Goes.go (R:=rules A C) (x:=x) (i:=j) (v:=0) (t:=t)
    hq hl (Nat.zero_lt_succ 0) (by simp only [rules,flat,hb];exact w)
  exact ⟨j+1,by simpa only [rules,flat,ha] using step⟩

lemma forward (hd : Deterministic A) (hc : A.bound n ≤ C n)
    (p : (A.system n).Run x q t) :
    Has (rules A C) x (A.code n q) t := by
  induction p with
  | @done q he => rw [(A.code_one n q).mpr he]; exact ⟨_,.done⟩
  | silent e _ ih => exact prepend_move hd hc (Machine.internal_move e) ih
  | probe e _ ih => exact prepend_move hd hc (Machine.query_move e) ih

lemma back (p : Goes (rules A C) x i (A.code n q) t) :
    (A.system n).Run x q t := by
  induction i generalizing q t with
  | zero =>
    generalize e : A.code n q = j at p
    cases p
    exact .done ((A.code_one ..).mp e)
  | succ i ih =>
    cases p with
    | @go _ _ v u _ hl _ z =>
      have ha := mt (A.code_one n q).mpr hl.1
      obtain ⟨r,move,he⟩ := action_move (x:=x) (v:=v) ha z.not_two
      change Goes _ x i ((action A (regs n (A.code n q) v)).to x) u at z
      rw [he] at z
      exact Machine.attach move (ih z)

lemma at_start (hd : Deterministic A) (hc : A.bound n ≤ C n) :
    (A.system n).Run x (A.start n) t ↔ Has (rules A C) x 0 t := by
  constructor
  · intro h
    obtain ⟨j,p⟩ := forward hd hc h
    have h₀ : 0 < C n := Nat.lt_of_lt_of_le (by unfold Machine.bound; omega) hc
    have step := Goes.go (R:=rules A C) (x:=x) (i:=j) (v:=0) (t:=t)
      h₀ init_live (Nat.zero_lt_succ 0)
      (by simp only [rules,flat,start,skip,Action.to]; exact p)
    exact ⟨_,by simpa only [rules,flat,start,skip,no_ask,List.nil_append] using step⟩
  · rintro ⟨i,p⟩
    cases p with
    | @go _ _ v u _ _ _ z =>
      simp only [rules,flat,start,skip,Action.to] at z
      simp only [rules,flat,start,skip,no_ask,List.nil_append]
      exact back (C:=C) z

/-- The simulation is uniform in the length and preserves literal trace
lists, including duplicates and their order. -/
theorem simulate (hd : Deterministic A) :
    ∃ P : Program, P.guesses=0 ∧ Single P ∧ P.language=A.family.language ∧
      ∀ n (x : Tape n) (t), (A.system n).Run x (A.system n).initial t ↔ Success P x t := by
  obtain ⟨u,b⟩ := A.bound_poly
  obtain ⟨P,one,_,det,e⟩ := write_program (fixed A) u 0
  have he (n : ℕ) (x : Tape n) (t) :
      (A.system n).Run x (A.system n).initial t ↔ Success P x t := by
    rw [counted,e]
    exact at_start (C:=fun n => (n+2)^(u+2)) hd
      (Nat.le_trans (b n) (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨P,det,one,?_,he⟩
  funext n x
  apply propext
  rw [Success.language]
  exact exists_congr fun t => (he n x t).symm

#print axioms simulate

end FirstBatch.VI.DetTape
