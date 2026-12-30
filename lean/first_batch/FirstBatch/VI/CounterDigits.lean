import FirstBatch.VI.CounterMultiply

/-! # VI. A unary quotient-remainder counter loop

Each unit consumed from the dividend increments the remainder. A second
countdown signals when to reset the remainder and increment the quotient.
Zero divisors are handled before entering this loop. -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

def digitReset (i : ℕ) : Code :=
  .seq (.inc (i+3)) (.seq (clear (i+4)) (copy (i+1) (i+2) (i+5)))

def digitStep (i : ℕ) : Code :=
  .seq (.dec i) (.seq (.dec (i+2)) (.cond (i+2) (digitReset i) (.inc (i+4))))

def digitInit (i : ℕ) : Code :=
  .seq (clear (i+3)) (.seq (clear (i+4)) (copy (i+1) (i+2) (i+5)))

structure Digits (i a b : ℕ) (r : R) (m : ℕ) (s : R) : Prop where
  frame : Frame i r s
  dividend : s i = m
  divisor : s (i+1) = b
  room : s (i+2) = b - s (i+4)
  small : s (i+4) < b
  balance : s (i+3) * b + s (i+4) + m = a

lemma digit_reset (hk : b < k) (hq : s (i+3)+1 < k) (hb : s (i+1) = b) :
    ∃ u, Exec k x (digitReset i) s u [] ∧ Frame (i+2) s u ∧
      u (i+2) = b ∧ u (i+3) = s (i+3)+1 ∧ u (i+4) = 0 := by
  let p := update s (i+3) (s (i+3)+1)
  let q := update p (i+4) 0
  have qc : q (i+1) = b := by simp [q,p,update_apply,hb]
  have e := exec_copy (k:=k) (x:=x) (i:=i+1) (j:=i+2) (l:=i+5) q
    (by omega) (by omega) (by omega) (by rw [qc];exact hk)
  refine ⟨_,(Exec.inc s (i+3) hq).before ((exec_clear p (i+4)).before e),?_,?_,?_,?_⟩
  · exact (((Frame.write s (by omega) _).put (by omega) _).put (by omega) _).put (by omega) _
  · rw [update_self,qc]
  · simp [q,p,update_apply]
  · simp [q,p,update_apply]

lemma digit_init (hk : 0 < b) (h : b < k) (hp : r i = a) (hb : r (i+1) = b) :
    ∃ u, Exec k x (digitInit i) r u [] ∧ Digits i a b r a u := by
  let p := update r (i+3) 0
  let q := update p (i+4) 0
  have qc : q (i+1) = b := by simp [q,p,update_apply,hb]
  have e := exec_copy (k:=k) (x:=x) (i:=i+1) (j:=i+2) (l:=i+5) q
    (by omega) (by omega) (by omega) (by rw [qc];exact h)
  refine ⟨_,(exec_clear r (i+3)).before ((exec_clear p (i+4)).before e),
    ?_,?_,?_,?_,?_,?_⟩
  · exact (((Frame.write r (by omega) _).put (by omega) _).put (by omega) _).put (by omega) _
  all_goals simp [q,p,update_apply,hb,hp,hk]

lemma digit_step (hk : 0 < b) (ha : a < k) (hb : b < k)
    (h : Digits i a b r (m+1) s) :
    ∃ u, Exec k x (digitStep i) s u [] ∧ Digits i a b r m u := by
  let p := update s i (s i-1)
  let q := update p (i+2) (p (i+2)-1)
  have hq : q (i+2) = b - s (i+4) - 1 := by simp [q,p,update_apply,h.room]
  have hc : q i = m := by simp [q,p,update_apply,h.dividend]
  have hd : q (i+1) = b := by simp [q,p,update_apply,h.divisor]
  have he : q (i+3) = s (i+3) := by simp [q,p,update_apply]
  have hf : Frame i r q := (h.frame.put (by omega) _).put (by omega) _
  have hb₀ := h.balance
  have hs := h.small
  by_cases hz : q (i+2) = 0
  · have hw : q (i+3)+1 < k := by
      have hw := Nat.mul_le_mul_left (s (i+3)) hk
      rw [Nat.mul_one] at hw
      omega
    obtain ⟨u,e,g,hu,hv,hw⟩ := digit_reset (x:=x) hb hw hd
    refine ⟨u,(Exec.dec s i).before ((Exec.dec p (i+2)).before (.zero hz e)),
      hf.trans (g.mono (by omega)),?_,?_,?_,?_,?_⟩
    · rw [g _ (by omega),hc]
    · rw [g _ (by omega),hd]
    · rw [hu,hw,Nat.sub_zero]
    · rw [hw]; exact hk
    · rw [hv,hw,he,Nat.add_mul,Nat.one_mul]; omega
  · have hrem : q (i+4) = s (i+4) := by simp [q,p,update_apply]
    have e := Exec.inc (k:=k) (x:=x) q (i+4) (by omega)
    refine ⟨_,(Exec.dec s i).before ((Exec.dec p (i+2)).before (.pos hz e)),
      hf.put (by omega) _,?_,?_,?_,?_,?_⟩
    all_goals simp [update_apply,hc,hd,he,hrem] <;> omega

lemma digit_loop (hp : 0 < b) (ha : a < k) (hb : b < k) (h : Digits i a b r a s) :
    ∃ u, Exec k x (.loop i (digitStep i)) s u [] ∧ Frame i r u ∧
      u (i+3) = a/b ∧ u (i+4) = a%b := by
  obtain ⟨u,p,hf⟩ := Exec.repeat (Digits i a b r) (x:=x) (i:=i)
    (fun _ _ => digit_step hp ha hb) (fun _ _ h => h.dividend) h
  have he := hf.balance
  have hs := hf.small
  rw [Nat.add_zero] at he
  refine ⟨_,p,hf.frame,?_,?_⟩
  · exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,Nat.one_mul]; omega)).symm
  · rw [← he,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]

end FirstBatch.VI.Counter
