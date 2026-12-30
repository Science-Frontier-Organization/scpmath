import FirstBatch.VI.CounterBounds

/-! # VI. Realizing the branching word, with no choice for deterministic programs -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}
open Function

namespace Sim
variable {P : Program} {A : Term} {q : P.Q n} {z : P.V n}

def allowance (P : Program) : Code :=
  .seq (load src 4 (powerWord P.guesses)) (.dec 4)

def choose (P : Program) : Code :=
  if P.guesses = 0 then .skip else .seq (allowance P) (pickUpTo 2 4)

@[simp] theorem det_allowance (P : Program) : (allowance P).det = true := by
  simp [allowance,Code.det]

lemma det_choose (h : P.guesses=0) : (choose P).det = true := by simp [choose,h,Code.det]

lemma Loaded.frame (h : Loaded q z r) (hf : Frame 4 r s) : Loaded q z s :=
  Sources.Reads.frame h src_below hf

lemma Loaded.write (h : Loaded q (blank P n) r) (z : P.V n) :
    Loaded q z (update (update r 4 0) 2 (r 2 + z.val)) := by
  have he : r 2 = 0 := h.2.2.1
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  change r 2 + z.val = z.val
  rw [he,Nat.zero_add]

lemma start_allowance (h : Room P A n k) (hr : Ready q r) :
    ∃ s, Exec k x (allowance P) r s [] ∧ Loaded q (blank P n) s ∧
      s 4 = P.branching n - 1 := by
  obtain ⟨s,p,hf,he⟩ := exec_load (x:=x) (powerWord P.guesses) src_below hr.loaded
    (P.env_bound n q (blank P n)) h.count
  rw [powerWord_ok] at he
  change s 4 = P.branching n at he
  refine ⟨_,p.before (.dec s 4),hr.loaded.frame (hf.put (by omega) _),?_⟩
  rw [update_self,he]

lemma forward_choice (h : Room P A n k) (hr : Ready q r) (z : P.V n) :
    ∃ s, Exec k x (choose P) r s [] ∧ Loaded q z s := by
  rw [choose]
  split
  · rename_i hd
    have he : z = blank P n := by
      have hz : z.val < P.branching n := z.isLt
      change z.val < (n+2)^P.guesses at hz
      rw [hd,Nat.pow_zero] at hz
      exact Fin.ext (show z.val = 0 by omega)
    rw [he]
    exact ⟨r,.skip _,hr.loaded⟩
  obtain ⟨s,p,hs,he⟩ := start_allowance (x:=x) h hr
  have hz : z.val < P.branching n := z.isLt
  have hu : s 2 = 0 := hs.2.2.1
  have hk := h.choices
  exact ⟨_,p.before (pick_forward (by decide : (2:ℕ) ≠ 4) s
    (a:=z.val) (by omega) (by omega)),hs.write z⟩

lemma back_choice (h : Room P A n k) (hr : Ready q r)
    (p : Exec k x (choose P) r s t) :
    t = [] ∧ ∃ z, Loaded q z s := by
  rw [choose] at p
  split at p
  · cases p
    exact ⟨rfl,_,hr.loaded⟩
  obtain ⟨u,f,hu,he⟩ := start_allowance (x:=x) h hr
  obtain ⟨a,ha,ht,hs⟩ := pick_back (by decide : (2:ℕ) ≠ 4)
    ((f.after_iff (det_allowance _)).mp p)
  have hb : 0 < P.branching n := Nat.pow_pos (by omega)
  rw [hs]
  exact ⟨ht,⟨a,by omega⟩,hu.write ⟨a,by omega⟩⟩

end Sim
end FirstBatch.VI.Counter
