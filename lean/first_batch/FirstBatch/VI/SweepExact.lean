import FirstBatch.VI.SweepTable

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

noncomputable section
variable {σ : Type} {a : Cmd σ} {s : σ} (L : Labels a s) (d n : ℕ)

def cfg (l : List (Cmd σ)) (p : State σ (span d n)) : (table L d).Config n :=
  (L.tag p.aux l,p.head,p.work,p.addr)

theorem is_final (l : List (Cmd σ)) (p : State σ (span d n)) (m : l ∈ PCs a) :
    (table L d).accepts n (cfg L d n l p) ↔ l = [] := by
  change L.tag p.aux l ∈ (table L d).accepting ↔ _
  rw [final]
  exact ⟨fun ⟨_,h⟩ => (L.inj (exit a) m h).2.symm,fun h => ⟨p.aux,by rw [h]⟩⟩

theorem step_iff (l : List (Cmd σ)) (p : State σ (span d n)) (m : l ∈ PCs a)
    (ans : Option Bool) (q : (table L d).Config n) :
    (table L d).goes n (cfg L d n l p) ans q ↔
      ∃ z k e, Next p.aux (p.see n) l ans z k e ∧ cfg L d n k (p.go z e) = q := by
  constructor
  · rintro ⟨_,r,hr,src,see,rep,tgt⟩
    obtain ⟨s',l',v,ans',z,k,e,m',b,rfl⟩ := (present L d _).mp hr
    change L.tag s' l' = L.tag p.aux l at src
    change v = p.see n at see
    change ans' = ans at rep
    obtain ⟨rfl,rfl⟩ := L.inj m' m src
    subst v ans'
    exact ⟨z,k,e,b,tgt⟩
  · rintro ⟨z,k,e,b,rfl⟩
    refine ⟨?_,rule L p.aux l (p.see n) ans z k e,
      (present L d _).mpr ⟨_,_,_,_,_,_,_,m,b,rfl⟩,rfl,rfl,rfl,rfl⟩
    intro h
    have eq := (is_final L d n l p m).mp h
    subst l
    cases b

variable {n} {x : Tape n} {t : List (Fin n)}

theorem forward {l : List (Cmd σ)} {p : State σ (span d n)}
    (m : l ∈ PCs a) (h : Path x l p t) :
    ((table L d).system n).Run x (cfg L d n l p) t := by
  induction h with
  | done => exact .done ((is_final L d n _ _ m).mpr rfl)
  | @move p l ans z k e t u j rep _ ih =>
    have go := (step_iff L d n l p m ans _).mpr ⟨_,_,_,j,rfl⟩
    have cont := ih (pc_next m j)
    cases rep with
    | silent => exact .silent (.inl go) cont
    | read =>
      by_cases hi : addressOf p.addr < n
      · rw [ask,dif_pos hi]
        rw [bits,dif_pos hi] at go
        exact .probe ⟨rfl,go⟩ cont
      · rw [ask,dif_neg hi]
        rw [bits,dif_neg hi] at go
        exact .silent (.inr ⟨Nat.le_of_not_gt hi,go⟩) cont

theorem reverse {q : (table L d).Config n} (h : ((table L d).system n).Run x q t) :
    ∀ l (p : State σ (span d n)), l ∈ PCs a → cfg L d n l p = q → Path x l p t := by
  induction h with
  | done fin =>
    rintro l p m rfl
    rw [(is_final L d n _ _ m).mp fin]
    exact .done _
  | silent g _ ih =>
    rintro l p m rfl
    rcases g with g | ⟨big,g⟩
    · obtain ⟨z,k,e,b,rfl⟩ := (step_iff L d n l p m _ _).mp g
      exact .move b .silent (ih k _ (pc_next m b) rfl)
    · change n ≤ addressOf p.addr at big
      obtain ⟨z,k,e,b,rfl⟩ := (step_iff L d n l p m _ _).mp g
      have r : Reply x (addressOf p.addr) (some false) [] := by
        simpa only [bits,ask,dif_neg (not_lt.mpr big)] using Reply.read (x:=x) (i:=addressOf p.addr)
      exact .move b r (ih k _ (pc_next m b) rfl)
  | @probe q v t i g _ ih =>
    rintro l p m rfl
    obtain ⟨e,g⟩ := g
    change addressOf p.addr = i.val at e
    obtain ⟨z,k,e',b,rfl⟩ := (step_iff L d n l p m _ _).mp g
    have r : Reply x (addressOf p.addr) (some (x i)) [i] := by
      rw [e]
      simpa only [bits,ask,dif_pos i.isLt] using Reply.read (x:=x) (i:=i.val)
    exact .move b r (ih k _ (pc_next m b) rfl)

def blank (s : σ) (d n : ℕ) : State σ (span d n) :=
  ⟨s,⟨0,span_pos ..⟩,fun _ => false,fun _ => false⟩

theorem table_iff (x : Tape n) (t) :
    ((table L d).system n).Run x (table L d |>.start n) t ↔
      ∃ q, Run x a (blank s d n) q t := by
  have init : cfg L d n [a] (blank s d n) = (table L d).start n := by
    unfold cfg blank
    simp only [L.first]
    rfl
  rw [← singleton,← init]
  exact ⟨fun h => reverse L d h _ _ (entry a) rfl,forward L d (entry a)⟩

#print axioms table_iff
end
end FirstBatch.VI.Sweep
