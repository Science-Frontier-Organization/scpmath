import FirstBatch.VI.CounterLoad

/-! # VI. Correctness of the term compiler with an explicit workspace bound -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function
variable {L : Sources} {e : Env} {f : Term}

theorem exec_load (t : Term) (hl : L.Below i) (hr : L.Reads e r)
    (hb : Term.Fits e b) (hk : 2*(t.limit b+1) < k) :
    Gives k x (load L i t) r i (t.eval e) := by
  induction t generalizing i r with
  | val a =>
    rw [Term.limit] at hk
    exact gives_literal r i (by omega)
  | len =>
    rw [Term.limit] at hk
    rw [Term.eval,← hr.1]
    exact gives_copy r hl.1 (by rw [hr.1]; have := hb.1; omega)
  | state =>
    rw [Term.limit] at hk
    rw [Term.eval,← hr.2.1]
    exact gives_copy r hl.2.1 (by rw [hr.2.1]; have := hb.2.1; omega)
  | guess =>
    rw [Term.limit] at hk
    rw [Term.eval,← hr.2.2.1]
    exact gives_copy r hl.2.2.1 (by rw [hr.2.2.1]; have := hb.2.2.1; omega)
  | var a =>
    rw [Term.limit] at hk
    rw [Term.eval,← hr.2.2.2 a]
    exact gives_copy r (hl.2.2.2 a) (by rw [hr.2.2.2]; have := hb.2.2.2 a; omega)
  | add a d ih₁ ih₂ =>
    have hv := Term.bounded hb (.add a d)
    rw [Term.limit] at hk hv
    rw [Term.eval] at hv
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u _ ha hd
    rw [← ha,← hd]
    exact gives_add u (by omega)
  | sub a d ih₁ ih₂ =>
    rw [Term.limit] at hk
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u _ ha hd
    rw [← ha,← hd]
    exact gives_sub u i
  | mul a d ih₁ ih₂ =>
    have hv := Term.bounded hb (.mul a d)
    rw [Term.limit] at hk hv
    rw [Term.eval] at hv
    have hx : a.limit b + 1 ≤ (a.limit b+1)*(d.limit b+1) := by
      rw [Nat.mul_succ]; omega
    have hy : d.limit b + 1 ≤ (a.limit b+1)*(d.limit b+1) := by
      rw [Nat.succ_mul]; omega
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u _ ha hd
    rw [← ha,← hd]
    exact gives_mul u (by rw [ha,hd]; omega)
  | div a d ih₁ ih₂ =>
    have ha := Term.bounded hb a
    have hd := Term.bounded hb d
    rw [Term.limit] at hk
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u _ he hf
    rw [← he,← hf]
    exact gives_divide false u (by omega) (by omega)
  | mod a d ih₁ ih₂ =>
    have ha := Term.bounded hb a
    have hd := Term.bounded hb d
    rw [Term.limit] at hk
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u _ he hf
    rw [← he,← hf]
    exact gives_divide true u (by omega) (by omega)
  | high a ih =>
    have hv := Term.bounded hb a
    rw [Term.limit] at hk
    obtain ⟨s,p,hf,he⟩ := ih hl hr (by omega)
    have g := gives_high (x:=x) (k:=k) (i:=i) s (by omega)
    rw [he] at g
    exact g.pre p hf
  | cond a d y z ih₁ ih₂ ih₃ ih₄ =>
    rw [Term.limit] at hk
    rw [load,Term.eval]
    refine gives_binary (ih₁ hl hr (by omega))
      (fun s hs => ih₂ (hl.mono (Nat.le_succ _)) (hr.frame hl hs) (by omega)) ?_
    intro u hf ha hd
    exact gives_branch ha hd
      (fun s hs => ih₃ hl (hr.frame hl (hf.trans hs)) (by omega))
      (fun s hs => ih₄ hl (hr.frame hl (hf.trans hs)) (by omega))

theorem exec_assign (t : Term) (hl : L.Below i) (hj : j < i) (hr : L.Reads e r)
    (hb : Term.Fits e b) (hk : 2*(t.limit b+1) < k) :
    ∃ u, Exec k x (assign L i j t) r u [] ∧ Frame i (update r j (t.eval e)) u := by
  obtain ⟨s,p,hf,he⟩ := exec_load (x:=x) t hl hr hb hk
  have h := Term.bounded hb t
  have q := exec_move (x:=x) (k:=k) (i:=i) (j:=j) s (by omega) (by omega)
  rw [he] at q
  refine ⟨_,p.before q,fun l hl => ?_⟩
  simp only [update_apply,Nat.ne_of_lt hl,ite_false,hf l hl]

/-- Arbitrary execution can only produce this output and no queries. -/
theorem assign_exact (t : Term) (hl : L.Below i) (hj : j < i) (hr : L.Reads e r)
    (hb : Term.Fits e b) (hk : 2*(t.limit b+1) < k) (p : Exec k x (assign L i j t) r u w) :
    w = [] ∧ Frame i (update r j (t.eval e)) u := by
  obtain ⟨_,q,hf⟩ := exec_assign (x:=x) t hl hj hr hb hk
  obtain ⟨rfl,rfl⟩ := p.unique (det_assign ..) q
  exact ⟨rfl,hf⟩

end FirstBatch.VI.Counter
