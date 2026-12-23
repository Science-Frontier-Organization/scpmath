import Virtual

namespace Phase7B.Probe
open Uniform

variable {K C D : Nat → Nat} {P : Program} {n : Nat} {a : Term}
variable {x : Tape n} {q i : Nat}

theorem push {r} (g : P.guard=.read a) (hc : P.cap (K n) ≤ C n) (hd : P.branching (K n) ≤ D n)
    (p : Goes (ordinary P) (window (K n) x) i q r) :
    Goes (rebase P a K C D) x i q (retape n r) := by
  induction p with
  | done => exact .done
  | @go j s v t h l w _ ih =>
    obtain ⟨r,e⟩ := mapped_ok (x:=x) (C:=C) (D:=D) (K:=K) g h w
    rw [retape_cat,←r]
    exact .go (Nat.lt_of_lt_of_le h hc) l (Nat.lt_of_lt_of_le w hd) (by rw [e]; exact ih)

theorem pull {t} (g : P.guard=.read a) (p : Goes (rebase P a K C D) x i q t) :
    ∃ r, Goes (ordinary P) (window (K n) x) i q r ∧ t=retape n r := by
  induction p with
  | done => exact ⟨[],.done,rfl⟩
  | @go j s v t _ l _ h ih =>
    have valid : s<P.cap (K n) ∧ v<P.branching (K n) :=
      Classical.byContradiction fun no => h.not_two (mapped_invalid no)
    obtain ⟨r,y,eq⟩ := ih
    obtain ⟨a,b⟩ := mapped_ok (x:=x) (C:=C) (D:=D) (K:=K) g valid.1 valid.2
    rw [b] at y
    exact ⟨_,Goes.go (v:=v) valid.1 l valid.2 y,by rw [a,eq,retape_cat]⟩

theorem rescale (h : Length K) (P : Program) :
    ∃ A : Program, Single A ∧ (P.guesses=0 → A.guesses=0) ∧
    ∀ {n} (x : Tape n) (t), Success A x t ↔
      ∃ r, Success P (window (K n) x) r ∧ t=retape n r := by
  obtain ⟨B,⟨u,g⟩,w,s⟩ := single_probe P
  obtain ⟨p,j,det,c,d⟩ := h.sizes B
  obtain ⟨A,one,_,y,v⟩ := write_program (mapped_fixed h B u) p j
  refine ⟨A,one,fun hg => y.trans (det (w.trans hg)),?_⟩
  intro n x t
  rw [counted,v]
  constructor
  · rintro ⟨i,a⟩
    obtain ⟨r,b,he⟩ := pull (K:=K) (C:=fun m => (m+2)^(p+2)) (D:=fun m => (m+2)^j) g a
    exact ⟨r,(s _ _).mp ((counted ..).mpr ⟨_,b⟩),he⟩
  · rintro ⟨r,b,rfl⟩
    obtain ⟨i,a⟩ := (counted ..).mp ((s _ _).mpr b)
    exact ⟨i,push g (c n) (d n) a⟩

theorem rescale_language (h : Length K) (P : Program) :
    ∃ A : Program, A.language = changed K P.language ∧ (P.guesses=0 → A.guesses=0) ∧
      ∀ k, P.family.Limited k → A.family.Limited (fun n => k (K n)) := by
  obtain ⟨A,_,det,e⟩ := rescale h P
  have he : A.language = changed K P.language := by
    funext n x
    apply propext
    unfold changed
    rw [Success.language,Success.language]
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨r,a,_⟩ := (e x u).mp hu
      exact ⟨r,a⟩
    · rintro ⟨r,a⟩
      exact ⟨_,(e x _).mpr ⟨_,a,rfl⟩⟩
  refine ⟨A,he,det,?_⟩
  intro k b n x hx
  have h' : P.language (K n) (window (K n) x) := by
    change A.language n x at hx
    rw [he] at hx
    exact hx
  obtain ⟨t,a,w⟩ := b _ _ h'
  exact ⟨_,(e x _).mpr ⟨t,a,rfl⟩,Nat.le_trans (retape_cost n _) w⟩

theorem scale_L (h : Length K) {f} (hf : L f) : L (changed K f) := by
  obtain ⟨P,d,rfl⟩ := hf
  obtain ⟨A,e,v,_⟩ := rescale_language h P
  exact ⟨A,v d,e⟩

theorem scale_limit (h : Length K) {f k} (hf : Limited k f) :
    Limited (fun n => k (K n)) (changed K f) := by
  obtain ⟨P,d,rfl⟩ := hf
  obtain ⟨A,e,_,v⟩ := rescale_language h P
  exact ⟨A,v _ d,e⟩

theorem full : Sub NL (Limited (fun n => n)) := by
  rintro f ⟨P,rfl⟩
  refine ⟨P,?_,rfl⟩
  rintro n x ⟨t,r⟩
  exact ⟨t,r,total_cost _⟩

#print axioms rescale
#print axioms scale_L
#print axioms scale_limit
end Phase7B.Probe
