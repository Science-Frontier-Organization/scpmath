import FirstBatch.VI.SweepCompile
import FirstBatch.VI.TapeOutput

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Turn a finite table into a length transducer by replacing the
answer on the all-zero input by an internal action. The output proof
below retains the exact final address track. -/

def erase {c : ℕ} (r : Rule c) : Rule c := {r with answer := none}
def offline (A : Machine) := {A with rules :=
  (A.rules.filter (fun r : Rule A.controls => decide (r.answer ≠ some true))).map erase}

theorem kept {A : Machine} {t : Rule A.controls} :
    t ∈ (offline A).rules ↔ ∃ r ∈ A.rules, r.answer ≠ some true ∧ erase r = t := by
  simp [offline,and_assoc]

theorem offline_free (A : Machine) : QueryFree (offline A) := by
  intro r hr
  obtain ⟨t,_,_,rfl⟩ := kept.mp hr
  rfl

theorem offline_det {A : Machine} (d : Deterministic A) : Deterministic (offline A) := by
  intro u hu w hw
  obtain ⟨r,hr,hr',rfl⟩ := kept.mp hu
  obtain ⟨t,ht,ht',rfl⟩ := kept.mp hw
  intro e f
  obtain ⟨k,g⟩ := d r hr t ht e f
  refine ⟨rfl,fun _ => congrArg erase (g ?_)⟩
  generalize r.answer = i at k hr' ⊢
  generalize t.answer = j at k ht' ⊢
  cases i with
  | none => cases j <;> simp_all
  | some x => cases j with
    | none => simp at k
    | some y => cases x <;> cases y <;> simp_all

variable {σ : Type} {a : Cmd σ} {s : σ} {L : Labels a s} {d n v : ℕ}
    {l k : List (Cmd σ)} {p q : State σ (span d n)}

noncomputable section

def Out (L : Labels a s) (d n : ℕ) (l : List (Cmd σ)) (p : State σ (span d n)) (v : ℕ) :=
  Outputs (offline (table L d)) n (cfg L d n l p) v

theorem out_step {ans z e} (m : l ∈ PCs a) (j : Next p.aux (p.see n) l ans z k e)
    (ok : ans ≠ some true) (g : Out L d n k (p.go z e) v) : Out L d n l p v := by
  have u := (step_iff L d n _ _ m _ _).mpr ⟨z,k,e,j,rfl⟩
  obtain ⟨b,r,hr,f,i,c,y⟩ := u
  exact .step ⟨b,erase r,kept.mpr ⟨r,hr,c.symm ▸ ok,rfl⟩,f,i,rfl,y⟩ g

theorem out_stay (m : l ∈ PCs a)
    (j : Next p.aux (p.see n) l none p.aux k (retain (p.see n)))
    (g : Out L d n k p v) : Out L d n l p v :=
  out_step m j (by decide) (by rw [go_stay]; exact g)

theorem out_enter {t : List (Fin n)} {b : Cmd σ}
    (u : Run (n:=n) (fun _ => false) b p q t)
    (m : ∀ k ∈ sites b l, k ∈ PCs a) (g : Out L d n l q v) : Out L d n (b::l) p v := by
  induction u generalizing l with
  | act => exact out_step (m _ (site ..)) (.act ..) (by decide) g
  | @probe f p =>
    refine out_step (m _ (site ..)) (.probe _ _ false) (by decide) ?_
    rw [go_stay]
    have w : bits (n:=n) (fun _ => false) (addressOf p.addr) = false := by unfold bits; split <;> rfl
    simpa only [sample,w] using g
  | seq _ _ ih jh =>
    exact out_stay (m _ (site ..)) (.seq ..)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl e)))))
        (jh (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr e))))) g))
  | pos z _ ih =>
    exact out_stay (m _ (site ..)) (.pos _ _ _ z)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl e))))) g)
  | neg z _ ih =>
    exact out_stay (m _ (site ..)) (.neg _ _ _ z)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr e))))) g)
  | stop z => exact out_stay (m _ (site ..)) (.stop _ _ z) g
  | step z _ _ ih jh =>
    exact out_stay (m _ (site ..)) (.step _ _ z)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr e))) (jh m g))
  | left _ ih =>
    exact out_stay (m _ (site ..)) (.left ..)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl e))))) g)
  | right _ ih =>
    exact out_stay (m _ (site ..)) (.right ..)
      (ih (fun _ e => m _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr e))))) g)

theorem produce {t : List (Fin n)} (u : Run (n:=n) (fun _ => false) a (blank s d n) q t) :
    Outputs (offline (table L d)) n ((offline (table L d)).start n) (addressOf q.addr) := by
  have init : cfg L d n [a] (blank s d n) = (offline (table L d)).start n := by
    unfold cfg blank
    simp only [L.first]
    rfl
  rw [←init]
  refine out_enter u (fun _ e => List.mem_cons.mpr (.inr e)) ?_
  exact Outputs.done (A:=offline (table L d)) (q:=cfg L d n [] q) ((is_final L d n [] q (exit a)).mpr rfl)

#print axioms produce
end
end FirstBatch.VI.Sweep
