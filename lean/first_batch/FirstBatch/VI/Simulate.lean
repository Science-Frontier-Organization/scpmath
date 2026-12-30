import FirstBatch.VI.Compiler

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe

namespace Sim
variable {A : Loop} {d n m q s v i : Nat} {P : Program} {t : Term}
variable {C D : Nat → Nat} {x : Tape n} {w : List (Fin n)} {z : List (Fin m)}

theorem forward (hm : m < base d n) (g : P.guard=.read t)
    (hc : peak A d P n ≤ C n) (hd : P.branching (base d n) ≤ D n)
    (p : Goes (ordinary P) (window m x) i q z) :
    Goes (rules A d P t C D) x i (addr A d n m q) (retape n z) := by
  induction p with
  | done => exact .done
  | @go i q v z hq l hv _ ih =>
    have size := Nat.lt_of_lt_of_le (addr_bound (A:=A) (P:=P) hm hq) hc
    have big : P.branching m ≤ P.branching (base d n) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_of_lt hm) _) _
    obtain ⟨a,b⟩ := transition (x:=x) (A:=A) (C:=C) (D:=D) hm l g hq hv
    rw [retape_cat,←a]
    exact .go size ((addr_live ..).mpr l) (Nat.lt_of_lt_of_le hv (Nat.le_trans big hd))
      (by rw [b]; exact ih)

theorem back (hm : m < base d n) (g : P.guard=.read t)
    (p : Goes (rules A d P t C D) x i (addr A d n m q) w) :
    ∃ z, Goes (ordinary P) (window m x) i q z ∧ w=retape n z := by
  induction i generalizing q w with
  | zero =>
    generalize e : addr A d n m q = a at p
    cases p with
    | done => rw [(addr_one ..).mp e]; exact ⟨[],.done,rfl⟩
  | succ i ih =>
    generalize e : addr A d n m q = a at p
    cases p with
    | @go _ _ v w _ l _ p =>
      subst a
      have lq := (addr_live ..).mp l
      have valid : q<P.cap m ∧ v<P.branching m :=
        Classical.byContradiction fun h => p.not_two (invalid hm lq h)
      obtain ⟨a,b⟩ := transition (x:=x) (A:=A) (C:=C) (D:=D) hm lq g valid.1 valid.2
      rw [b] at p
      obtain ⟨z,u,e⟩ := ih p
      exact ⟨_,Goes.go (v:=v) valid.1 lq valid.2 u,by rw [a,e,retape_cat]⟩

theorem silent {R : Rules} (hq : q<R.cap n) (l : live q) (hv : 0<R.choices n)
    (r : ∀ v, R.reads n q v = []) (j : ∀ v, R.jump x q v=s) :
    Has R x q w ↔ Has R x s w := by
  constructor
  · rintro ⟨i,p⟩
    cases p with
    | done => exact False.elim (l.1 rfl)
    | @go i _ v _ _ _ _ p =>
      rw [j] at p
      rw [r,List.nil_append]
      exact ⟨i,p⟩
  · rintro ⟨i,p⟩
    have h := Goes.go (t:=w) (R:=R) (x:=x) (i:=i) hq l hv (by rw [j]; exact p)
    rw [r,List.nil_append] at h
    exact ⟨_,h⟩

theorem startup (r : A.Run n s m) (hc : peak A d P n ≤ C n) (hd : 0 < D n) :
    Has (rules A d P t C D) x (pre s) w ↔
      Has (rules A d P t C D) x (addr A d n m 0) w := by
  have next (s) (hs : s < A.space n) :
      Has (rules A d P t C D) x (pre s) w ↔
      Has (rules A d P t C D) x (warm A d n s) w := by
    have h : pre s < C n := by
      apply Nat.lt_of_lt_of_le _ hc
      unfold pre peak zone
      split <;> omega
    apply silent h (pre_live _) hd
    · intro v
      simp only [rules,flat,pre_action hs,skip,no_ask]
    · intro v
      simp only [rules,flat,pre_action hs,skip,Action.to]
  induction r with
  | stop hs ht => rw [next _ hs,warm,if_pos ht]
  | step hs ht _ ih => rw [next _ hs,warm,if_neg ht]; exact ih

theorem simulate {K} (h : LogMap K) (P : Program) :
    ∃ R : Program, Single R ∧ (P.guesses=0 → R.guesses=0) ∧
    ∀ {n} (x : Tape n) (w), Success R x w ↔
      ∃ z, Success P (window (K n) x) z ∧ w=retape n z := by
  obtain ⟨B,⟨t,g⟩,det,normal⟩ := single_probe P
  obtain ⟨d,hb⟩ := h.poly
  obtain ⟨A,run⟩ := h
  obtain ⟨u,j,keep,hc,hd⟩ := sizes A d B
  obtain ⟨R,one,_,he,er⟩ := write_program (compiled A d B t) u j
  refine ⟨R,one,fun h0 => he.trans (keep (det.trans h0)),?_⟩
  intro n x w
  let C := fun n : Nat => (n+2)^(u+2)
  let D := fun n : Nat => (n+2)^j
  have hm : K n < base d n := Nat.lt_succ_of_le (hb n)
  rw [counted,er]
  change Has (rules A d B t C D) x (pre 0) w ↔ _
  rw [startup (run n) (hc n) (show 0 < D n from Nat.pow_pos (by omega))]
  constructor
  · rintro ⟨i,p⟩
    obtain ⟨z,hz,e⟩ := back hm g p
    exact ⟨z,(normal _ _).mp ((counted ..).mpr ⟨_,hz⟩),e⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,p⟩ := (counted ..).mp ((normal _ _).mpr hz)
    exact ⟨_,forward hm g (hc n) (hd n) p⟩
end Sim

theorem theorem45 {K} (h : LogMap K) (P : Program) :
    ∃ A : Program, A.language = changed K P.language ∧ (P.guesses=0 → A.guesses=0) ∧
      ∀ k, P.family.Limited k → A.family.Limited (fun n => k (K n)) := by
  obtain ⟨A,_,det,e⟩ := Sim.simulate h P
  have he : A.language = changed K P.language := by
    funext n x
    apply propext
    unfold changed
    rw [Success.language,Success.language]
    exact ⟨fun ⟨u,hu⟩ => let ⟨r,a,_⟩ := (e x u).mp hu; ⟨r,a⟩,
      fun ⟨r,a⟩ => ⟨_,(e x _).mpr ⟨r,a,rfl⟩⟩⟩
  refine ⟨A,he,det,?_⟩
  intro k b n x hx
  have h' : P.language (K n) (window (K n) x) := by
    change A.language n x at hx
    rw [he] at hx
    exact hx
  obtain ⟨t,a,w⟩ := b _ _ h'
  exact ⟨_,(e x _).mpr ⟨t,a,rfl⟩,Nat.le_trans (retape_cost n _) w⟩

theorem log_L {K f} (h : LogMap K) (hf : L f) : L (changed K f) := by
  obtain ⟨P,d,rfl⟩ := hf
  obtain ⟨A,e,v,_⟩ := theorem45 h P
  exact ⟨A,v d,e⟩

theorem log_budget {K f k} (h : LogMap K) (hf : Limited k f) :
    Limited (fun n => k (K n)) (changed K f) := by
  obtain ⟨P,d,rfl⟩ := hf
  obtain ⟨A,e,_,v⟩ := theorem45 h P
  exact ⟨A,v _ d,e⟩

#print axioms Sim.simulate
#print axioms theorem45
end FirstBatch.VI
