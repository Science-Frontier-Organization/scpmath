import FirstBatch.VI.CounterRound

/-! # VI. Preservation and reflection of every accepting trace -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

theorem Exec.loop_induction (I : R → R → List (Fin n) → Prop)
    (stop : ∀ r : R, r i = 0 → I r r [])
    (step : ∀ r s u t w, r i ≠ 0 → Exec k x c r s t → I s u w → I r u (t ++ w))
    (p : Exec k x (.loop i c) r u t) : I r u t := by
  generalize e : Code.loop i c = a at p
  induction p <;> cases e
  · exact stop _ (by assumption)
  · rename_i h g _ _ ih
    exact step _ _ _ _ _ h g (ih rfl)

namespace Sim
variable {P : Program} {A : Term} {q : P.Q n} {z : P.V n}

def finish : Code := .seq (.dec 1) (.cond 1 (.inc 1) (clear 1))

def core (P : Program) (A : Term) : Code :=
  .seq (.loop 4 (round P A)) finish

def write (P : Program) (A : Term) : Code := .seq (literal 4 1) (core P A)

@[simp] lemma det_finish : finish.det = true := rfl

theorem det_write (h : P.guesses=0) (A : Term) : (write P A).det = true := by
  simp [write,core,Code.det,det_round h]

lemma exec_finish (h : Room P A n k) (hr : Ready q r) (he : r 4 = 0) :
    ∃ s, Exec k x finish r s [] ∧ (s 1 ≠ 0 ↔ q = P.yesState n) := by
  have hq : r 1 = q.val := hr.loaded.2.1
  have hn : ¬P.active n q := fun f => hr.live.mpr f he
  unfold Program.active at hn
  let u := update r 1 (r 1-1)
  have ey : q = P.yesState n ↔ q.val=1 := Fin.ext_iff
  by_cases e : q.val=1
  · have hu : u 1 = 0 := by simp [u,hq,e]
    have p := Exec.inc (k:=k) (x:=x) u 1 (by rw [hu];exact h.one)
    refine ⟨_,(Exec.dec r 1).before (.zero hu p),?_⟩
    rw [update_self,hu,ey]
    omega
  have hu : u 1 ≠ 0 := by unfold u; rw [update_self]; omega
  refine ⟨_,(Exec.dec r 1).before (.pos hu (exec_clear u 1)),?_⟩
  rw [update_self,ey]
  omega

theorem forward (h : Room P A n k) (hg : P.guard=.read A) (hr : Ready q r)
    (p : P.Macro x q t) : ∃ s, Exec k x (core P A) r s t ∧ s 1 ≠ 0 := by
  induction p generalizing r with
  | done =>
    have he : r 4 = 0 := by
      by_contra h₀
      exact (hr.live.mp h₀).1 rfl
    obtain ⟨s,e,hs⟩ := exec_finish (x:=x) h hr he
    exact ⟨_,(Exec.stop he).before e,hs.mpr rfl⟩
  | @go q z t hq _ ih =>
    obtain ⟨s,e,hs⟩ := forward_round (x:=x) h hg hr z
    obtain ⟨u,f,hu⟩ := ih hs
    obtain ⟨v,_,_,g,j,rfl⟩ := f.parts
    rw [← List.append_assoc]
    exact ⟨u,Exec.seq (.step (hr.live.mpr hq) e g) j,hu⟩

lemma back_loop (h : Room P A n k) (hg : P.guard=.read A)
    (p : Exec k x (.loop 4 (round P A)) r s t) :
    ∀ q : P.Q n, Ready q r → ∀ u w, Exec k x finish s u w → u 1 ≠ 0 →
      P.Macro x q (t ++ w) := by
  refine Exec.loop_induction (i:=4) (c:=round P A) (k:=k) (x:=x)
    (fun r s t => ∀ q : P.Q n, Ready q r → ∀ u w, Exec k x finish s u w → u 1 ≠ 0 →
      P.Macro x q (t ++ w)) ?_ ?_ p
  · intro r he q hr u w f hu
    obtain ⟨v,g,hv⟩ := exec_finish (x:=x) h hr he
    obtain ⟨rfl,rfl⟩ := f.unique det_finish g
    rw [hv.mp hu]
    exact .done
  · intro r s u t w he f ih q hr v z g hv
    obtain ⟨a,rfl,hs⟩ := back_round h hg hr f
    rw [List.append_assoc]
    exact .go (hr.live.mp he) (ih _ hs _ _ g hv)

theorem back (h : Room P A n k) (hg : P.guard=.read A) (hr : Ready q r)
    (p : Exec k x (core P A) r s t) (hs : s 1 ≠ 0) : P.Macro x q t := by
  obtain ⟨_,_,_,g,f,rfl⟩ := p.parts
  exact back_loop h hg g q hr _ _ f hs

theorem exact_trace (h : Room P A n k) (hg : P.guard=.read A) :
    Success P x t ↔ Accept (write P A) k x t := by
  obtain ⟨r,p,hr⟩ := accept_start (x:=x) h.one P
  change (P.system n).Run x (.inl (P.start n)) t ↔ _
  rw [P.exact_trace]
  constructor
  · intro a
    obtain ⟨s,f,hs⟩ := forward h hg hr a
    exact ⟨s,p.before f,hs⟩
  · rintro ⟨s,f,hs⟩
    exact back h hg hr ((p.after_iff (det_literal ..)).mp f) hs

end Sim
end FirstBatch.VI.Counter
