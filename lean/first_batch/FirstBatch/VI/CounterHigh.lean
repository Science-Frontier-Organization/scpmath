import FirstBatch.VI.CounterMultiply

/-! # VI. Highest power of two by countdown to the next doubling point -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

def high (a : ℕ) := 2 ^ a.log2

lemma high_le (a : ℕ) : high a ≤ a+1 := by
  by_cases h : a=0
  · simp [h,high,Nat.log2_zero]
  exact Nat.le_succ_of_le (Nat.log2_self_le h)

lemma high_lt (a : ℕ) : a < 2*high a := by
  have h := Nat.lt_log2_self (n:=a)
  rw [Nat.pow_succ,Nat.mul_comm] at h
  exact h

lemma high_step {a : ℕ} (h : a+1 < 2*high a) : high (a+1) = high a := by
  have ha := high_le a
  have hu : (a+1).log2 < a.log2+1 := by
    rw [Nat.log2_lt (Nat.succ_ne_zero _),Nat.pow_succ,Nat.mul_comm]
    exact h
  have hl : a.log2 ≤ (a+1).log2 := (Nat.le_log2 (Nat.succ_ne_zero _)).mpr ha
  unfold high
  rw [show (a+1).log2 = a.log2 by omega]

lemma high_double {a : ℕ} (h : a+1 = 2*high a) : high (a+1) = 2*high a := by
  have he : a+1 = 2^(a.log2+1) := by rw [Nat.pow_succ,Nat.mul_comm]; exact h
  rw [high,he,Nat.log2_two_pow,Nat.pow_succ,Nat.mul_comm]
  rfl

def twice (i : ℕ) : Code :=
  .seq (copy (i+1) (i+2) (i+3))
    (.seq (accumulate (i+1) (i+2) (i+3)) (copy (i+2) (i+1) (i+3)))

def highStep (i : ℕ) : Code :=
  .seq (.dec i) (.seq (.dec (i+2)) (.cond (i+2) (twice i) .skip))

def topBit (i : ℕ) : Code :=
  .seq (literal (i+1) 1) (.seq (literal (i+2) 2)
    (.seq (.loop i (highStep i)) (move (i+1) i)))

@[simp] lemma det_topBit (i) : (topBit i).det = true := rfl

lemma exec_twice (h : 2*r (i+1) < k) :
    ∃ u, Exec k x (twice i) r u [] ∧ Frame (i+1) r u ∧
      u (i+1) = 2*r (i+1) ∧ u (i+2) = 2*r (i+1) := by
  let s := update (update r (i+3) 0) (i+2) (r (i+1))
  have hs : s (i+2)+s (i+1) = 2*r (i+1) := by
    simp [s,update_apply,Nat.two_mul]
  let v := update (update s (i+3) 0) (i+2) (s (i+2)+s (i+1))
  have hv : v (i+2) = 2*r (i+1) := by unfold v; rw [update_self,hs]
  have e := exec_copy (x:=x) (k:=k) (i:=i+1) (j:=i+2) (l:=i+3) r
    (by omega) (by omega) (by omega) (by omega)
  have f := exec_accumulate (x:=x) (k:=k) (i:=i+1) (j:=i+2) (l:=i+3) s
    (by omega) (by omega) (by omega) (by omega)
  have g := exec_copy (x:=x) (k:=k) (i:=i+2) (j:=i+1) (l:=i+3) v
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,e.before (f.before g),?_,?_,?_⟩
  · have ha : Frame (i+1) r s := (Frame.write _ (by omega) _).put (by omega) _
    have hb : Frame (i+1) r v := (ha.put (by omega) _).put (by omega) _
    exact (hb.put (by omega) _).put (by omega) _
  · rw [update_self,hv]
  · simp [update_apply,hv]

structure Level (i a : ℕ) (r : R) (m : ℕ) (s : R) : Prop where
  frame : Frame i r s
  left : s i = m
  count : m ≤ a
  power : s (i+1) = high (a-m)
  room : s (i+2) = 2*high (a-m) - (a-m)

lemma level_step (ha : 2*(a+1) < k) (h : Level i a r (m+1) s) :
    ∃ u, Exec k x (highStep i) s u [] ∧ Level i a r m u := by
  let p := update s i (s i-1)
  let q := update p (i+2) (p (i+2)-1)
  let z := a-(m+1)
  have hw : a-m = z+1 := by unfold z; have := h.count; omega
  have hq : q (i+2) = 2*high z - z - 1 := by simp [q,p,update_apply,h.room,z]
  have hc : q i = m := by simp [q,p,update_apply,h.left]
  have hd : q (i+1) = high z := by simp [q,p,update_apply,h.power,z]
  have hf : Frame i r q := (h.frame.put (by omega) _).put (by omega) _
  have hb := high_lt z
  have he := Nat.le_of_succ_le h.count
  by_cases hz : q (i+2) = 0
  · have hl : z+1 = 2*high z := by omega
    obtain ⟨u,p₁,g,hu,hv⟩ := exec_twice (x:=x) (r:=q) (k:=k) (i:=i)
      (by have := high_le z; omega)
    refine ⟨u,(Exec.dec s i).before ((Exec.dec p (i+2)).before (.zero hz p₁)),
      hf.trans (g.mono (by omega)),?_,he,?_,?_⟩
    · rw [g _ (by omega),hc]
    · rw [hu,hd,hw,high_double hl]
    · rw [hv,hd,hw,high_double hl]; omega
  · have hl : z+1 < 2*high z := by omega
    refine ⟨q,(Exec.dec s i).before ((Exec.dec p (i+2)).before (.pos hz (.skip _))),
      hf,hc,he,?_,?_⟩
    · rw [hd,hw,high_step hl]
    · rw [hq,hw,high_step hl]; omega

lemma gives_high (r : R) (h : 2*(r i+1) < k) :
    Gives k x (topBit i) r i (high (r i)) := by
  let s := update r (i+1) 1
  let v := update s (i+2) 2
  have hl : Level i (r i) r (r i) v := by
    refine ⟨(Frame.write _ (by omega) _).put (by omega) _,?_,Nat.le_refl _,?_,?_⟩
    all_goals simp [v,s,update_apply,high,Nat.log2_zero]
  obtain ⟨u,p,hf⟩ := Exec.repeat (Level i (r i) r) (x:=x) (i:=i)
    (fun _ _ => level_step h) (fun _ _ h => h.left) hl
  have hp : u (i+1) = high (r i) := by simpa using hf.power
  obtain ⟨z,e,hz,he⟩ := gives_move (x:=x) (k:=k) (i:=i) (j:=i+1) u (by omega)
    (by have := high_le (r i); omega)
  have e₁ := exec_literal (k:=k) (x:=x) (a:=1) r (i+1) (by omega)
  have e₂ := exec_literal (k:=k) (x:=x) (a:=2) s (i+2) (by omega)
  exact ⟨_,e₁.before (e₂.before (p.before e)),hf.frame.trans hz,he.trans hp⟩

end FirstBatch.VI.Counter
