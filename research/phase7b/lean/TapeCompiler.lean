import ProbeNormal
import TapeReplay

namespace Phase7B.TapeMachine
open Uniform Probe

namespace Machine
variable {A : Machine} {C D : Nat → Nat} {n : Nat} {x : Tape n} {q r : A.Config n}
variable {s t : List (Fin n)} {i : Nat}

theorem extend_move (h : A.bound n ≤ C n) (d : A.rules.length ≤ D n)
    (v : A.move x q r s) (g : Has (flat C D A.action) x (A.code n r) t) :
    Has (flat C D A.action) x (A.code n q) (s++t) := by
  obtain ⟨j,w⟩ := g
  obtain ⟨active,k,hk,ea,eb⟩ := find_choice v
  have liveQ := later (A.code_live _ _ active).1
  have w' := Goes.go (R:=flat C D A.action) (x:=x) (i:=j) (v:=k) (t:=t)
    (Nat.lt_of_lt_of_le (A.code_fit ..) h) liveQ (Nat.lt_of_lt_of_le hk d)
    (by rw [flat]; simp only [eb]; exact w)
  refine ⟨j+1,?_⟩
  simpa only [flat,ea] using w'

theorem lift_run (h : A.bound n ≤ C n) (d : A.rules.length ≤ D n)
    (p : (A.system n).Run x q t) :
    Has (flat C D A.action) x (A.code n q) t := by
  induction p with
  | @done a e =>
    rw [(A.code_one n a).mpr e]
    exact ⟨_,.done⟩
  | silent e _ ih => exact extend_move h d (internal_move e) ih
  | probe e _ ih => exact extend_move h d (query_move e) ih

theorem drop_run (p : Goes (flat C D A.action) x i (A.code n q) t) :
    (A.system n).Run x q t := by
  induction i generalizing q t with
  | zero =>
    generalize e : A.code n q=j at p
    cases p
    exact .done ((A.code_one ..).mp e)
  | succ i ih =>
    cases p with
    | @go _ _ v u _ l _ z =>
      have active := mt (A.code_one n q).mpr l.1
      obtain ⟨r,w,e⟩ := find_move v active z.not_two
      change Goes _ x i ((A.action (regs n (A.code n q) v)).to x) u at z
      rw [e] at z
      exact attach w (ih z)

theorem convert (h : A.bound n ≤ C n) (d : A.rules.length ≤ D n) (pos : 0<D n) :
    (A.system n).Run x (A.start n) t ↔ Has (flat C D A.action) x 0 t := by
  constructor
  · intro p
    obtain ⟨j,w⟩ := lift_run h d p
    have init : 0 < C n := Nat.lt_of_lt_of_le (by unfold bound; omega) h
    have step := Goes.go (R:=flat C D A.action) (x:=x) (i:=j) (v:=0) (t:=t)
      init init_live pos (by simp only [flat,code_start,skip,Action.to]; exact w)
    refine ⟨j+1,?_⟩
    simpa only [flat,code_start,skip,no_ask,List.nil_append] using step
  · rintro ⟨k,z⟩
    cases z with
    | @go _ _ v r _ _ _ w =>
      have e : (flat C D A.action).jump x 0 v=A.code n (A.start n) := by
        simp only [flat,code_start,skip,Action.to]
      rw [e] at w
      have a : (flat C D A.action).reads n 0 v=[] := by simp only [flat,code_start,skip,no_ask]
      rw [a,List.nil_append]
      exact drop_run w

theorem simulate (A : Machine) :
    ∃ P : Program, Single P ∧ P.language=A.family.language ∧
      ∀ n (x : Tape n) (t), (A.system n).Run x (A.system n).initial t ↔ Success P x t := by
  obtain ⟨u,b⟩ := A.bound_poly
  obtain ⟨v,d⟩ := Poly.konst A.rules.length
  obtain ⟨P,one,_,_,e⟩ := write_program A.fixed u v
  have exact_run (n) (x : Tape n) (t) :
      (A.system n).Run x (A.system n).initial t ↔ Success P x t := by
    rw [counted,e]
    have a : A.bound n≤(n+2)^(u+2) := Nat.le_trans (b n) (Nat.pow_le_pow_right (by omega) (by omega))
    exact convert (C:=fun m => (m+2)^(u+2)) (D:=fun m => (m+2)^v)
      a (d n) (Nat.pow_pos (by omega))
  refine ⟨P,one,?_,exact_run⟩
  funext n x
  apply propext
  rw [Success.language]
  exact exists_congr fun t => (exact_run n x t).symm

end Machine

theorem contained (k : Nat → Nat) : Sub (Class k) (Limited k) := by
  rintro f ⟨A,rfl,b⟩
  obtain ⟨P,_,e,g⟩ := A.simulate
  refine ⟨P,?_,e⟩
  intro n x h
  have y : A.family.language n x := e ▸ (show P.language n x from h)
  obtain ⟨t,r,l⟩ := b n x y
  exact ⟨t,(g n x t).mp r,l⟩

#print axioms Machine.simulate
#print axioms contained
end Phase7B.TapeMachine
