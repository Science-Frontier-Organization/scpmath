import Continuation
import Separation

namespace Phase7B.Probe
open Uniform

variable {C : Nat → Nat} {P : Program} {n i q : Nat} {x : Tape n} {t : List (Fin n)}

theorem build_run (big : peak P n ≤ C n) (p : Goes (ordinary P) x i q t) :
    Has (micro P C) x (border q) t := by
  induction p with
  | done => exact ⟨0,.done⟩
  | @go i q v t hq l hv g ih =>
    have d : (ordinary P).jump x q v < P.cap n :=
      g.bounded (Nat.lt_trans (by decide) (P.room n))
    have y : Has (micro P C) x (out P x q v) t := by rw [out,if_pos d]; exact ih
    obtain ⟨j,h⟩ := (round big hq hv).add y
    have he : (micro P C).reads n (border q) v=[] := by
      simp only [micro,flat,act_border,skip,no_ask]
    have hv' : (micro P C).jump x (border q) v=inner P n q v 0 := by
      simp only [micro,flat,act_border,skip,Action.to]
    rw [←hv'] at h
    have z := Goes.go (R:=micro P C) (q:=border q) (v:=v)
      (Nat.lt_of_lt_of_le (border_fits hq) big) ((border_live q).mpr l) hv h
    rw [he,List.nil_append] at z
    exact ⟨_,z⟩

theorem recover (big : peak P n ≤ C n) (hq : q<P.cap n) (p : Goes (micro P C) x i (border q) t) :
    Has (ordinary P) x q t := by
  induction i using Nat.strongRecOn generalizing q t with
  | ind i ih =>
    generalize he : border q = a at p
    cases p with
    | done =>
      rw [(border_one q).mp he]
      exact ⟨_,.done⟩
    | @go j a v u _ actv hv g =>
      subst a
      have l := (border_live q).mp actv
      have hv' : v < P.branching n := hv
      simp only [micro,flat,act_border,Action.to,skip,no_ask,List.nil_append] at g ⊢
      obtain ⟨k,w,le,rfl,z⟩ := (round (x:=x) big hq hv').cut g
      have d : (ordinary P).jump x q v < P.cap n := by
        apply Classical.byContradiction
        intro no
        apply z.not_two
        rw [out,if_neg no]
      rw [out,if_pos d] at z
      obtain ⟨a,h⟩ := ih k (Nat.lt_succ_of_le le) d z
      exact ⟨_,Goes.go (v:=v) hq l hv h⟩

theorem single_probe (P : Program) :
    ∃ A : Program, Single A ∧ A.guesses=P.guesses ∧
      ∀ {n} (x : Tape n) (t), Success A x t ↔ Success P x t := by
  obtain ⟨u,b⟩ := has_room P
  obtain ⟨A,s,_,g,r⟩ := write_program (act_fixed P) u P.guesses
  refine ⟨A,s,g,?_⟩
  intro n x t
  rw [counted,counted,r]
  have h0 : 0 < P.cap n := Nat.lt_trans (by decide) (P.room n)
  exact ⟨fun h => recover (b n) h0 h.choose_spec,fun h => build_run (b n) h.choose_spec⟩

theorem Success.language (P : Program) {n} (x : Tape n) :
    P.language n x ↔ ∃ t, Success P x t := Iff.rfl

theorem normal_limit (k : Nat → Nat) (f : Language) :
    Limited k f ↔ ∃ A : Program, Single A ∧ A.family.Limited k ∧ A.language=f := by
  constructor
  · rintro ⟨P,b,rfl⟩
    obtain ⟨A,h,_,e⟩ := single_probe P
    have w : A.language = P.language := by
      funext n x
      simp only [Success.language,e]
    refine ⟨A,h,?_,w⟩
    intro n x hx
    have hp : P.language n x := w ▸ (show A.language n x from hx)
    obtain ⟨t,g,c⟩ := b n x hp
    exact ⟨t,(e x t).mpr g,c⟩
  · exact fun ⟨A,_,h,e⟩ => ⟨A,h,e⟩

#print axioms single_probe
#print axioms normal_limit
end Phase7B.Probe
