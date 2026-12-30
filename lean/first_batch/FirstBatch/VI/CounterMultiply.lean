import FirstBatch.VI.CounterCopy

/-! # VI. Arithmetic on adjacent registers with a preserved lower prefix -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

lemma Frame.put (h : Frame i r s) (hj : i ≤ j) (b : ℕ) : Frame i r (update s j b) :=
  h.trans (Frame.write _ hj _)

lemma Gives.pre (h : Gives k x d s i a) (hc : Exec k x c r s []) (hr : Frame i r s) :
    Gives k x (.seq c d) r i a := by
  obtain ⟨u,p,hu,hv⟩ := h
  exact ⟨u,hc.before p,hr.trans hu,hv⟩

lemma gives_move (r : R) (hij : i < j) (hb : r j < k) :
    Gives k x (move j i) r i (r j) :=
  ⟨_,exec_move r (Nat.ne_of_gt hij) hb,(Frame.write r (Nat.le_of_lt hij) _).put (Nat.le_refl _) _,
    update_self ..⟩

lemma gives_copy (r : R) (hji : j < i) (h : r j < k) :
    Gives k x (copy j i (i+1)) r i (r j) :=
  ⟨_,exec_copy r (by omega) (by omega) (by omega) h,
    (Frame.write r (by omega) _).put (Nat.le_refl _) _,update_self ..⟩

lemma gives_literal (r : R) (i : ℕ) (h : a < k) : Gives k x (literal i a) r i a :=
  ⟨_,exec_literal r _ h,Frame.write _ (Nat.le_refl _) _,update_self ..⟩

lemma gives_add (r : R) (h : r i + r (i+1) < k) :
    Gives k x (transfer (i+1) i) r i (r i + r (i+1)) :=
  ⟨_,exec_transfer r (by omega) h,(Frame.write r (by omega) _).put (Nat.le_refl _) _,update_self ..⟩

lemma gives_sub (r : R) (i : ℕ) :
    Gives k x (subtract (i+1) i) r i (r i - r (i+1)) :=
  ⟨_,exec_subtract r (by omega),(Frame.write r (by omega) _).put (Nat.le_refl _) _,update_self ..⟩

def productStep (i : ℕ) : Code :=
  .seq (.dec (i+1)) (accumulate i (i+2) (i+3))

def multiply (i : ℕ) : Code :=
  .seq (clear (i+2)) (.seq (.loop (i+1) (productStep i)) (move (i+2) i))

@[simp] lemma det_multiply (i : ℕ) : (multiply i).det = true := rfl

lemma product_loop (ha : r i = a) (hb : r (i+1) = b) (hz : r (i+2) = 0)
    (h : a*b < k) :
    ∃ u, Exec k x (.loop (i+1) (productStep i)) r u [] ∧
      Frame i r u ∧ u (i+2) = a*b := by
  let I := fun (m : ℕ) (s : R) =>
    Frame i r s ∧ s i = a ∧ s (i+1) = m ∧ s (i+2) = a*(b-m) ∧ m ≤ b
  have hstep (m : ℕ) (s : R) (hs : I (m+1) s) :
      ∃ u, Exec k x (productStep i) s u [] ∧ I m u := by
    obtain ⟨hf,ha,hb,hd,hl⟩ := hs
    have he : s (i+2) + s i = a*(b-m) := by
      rw [hd,ha,← Nat.mul_succ, show (b-(m+1)).succ=b-m by omega]
    let v := update s (i+1) (s (i+1)-1)
    have hz : v (i+2)+v i = a*(b-m) := by
      simp only [v,update_of_ne (show i+2 ≠ i+1 by omega),
        update_of_ne (show i ≠ i+1 by omega),he]
    have hk : v (i+2)+v i < k := by
      rw [hz]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.sub_le ..)) h
    have p := exec_accumulate (x:=x) (k:=k) (i:=i) (j:=i+2) (l:=i+3) v
      (by omega) (by omega) (by omega) hk
    refine ⟨_,(Exec.dec s (i+1)).before p,?_,?_,?_,?_,by omega⟩
    · exact ((hf.put (by omega) _).put (by omega) _).put (by omega) _
    · simp [v,update_apply,ha]
    · simp [v,update_apply,hb]
    · rw [update_self,hz]
  obtain ⟨u,p,hf,_,_,hc,_⟩ := Exec.repeat (i:=i+1) I hstep (fun _ _ h => h.2.2.1)
    (m:=b) (r:=r) ⟨Frame.refl _ _,ha,hb,by simp [hz],(Nat.le_refl _)⟩
  exact ⟨u,p,hf,by simpa using hc⟩

lemma gives_mul (r : R) (h : r i * r (i+1) < k) :
    Gives k x (multiply i) r i (r i * r (i+1)) := by
  obtain ⟨u,p,hf,hv⟩ := product_loop (x:=x) (i:=i) (r:=update r (i+2) 0)
    (by simp [update_apply]) (by simp [update_apply]) (update_self ..) h
  have g := gives_move (x:=x) (k:=k) (i:=i) (j:=i+2) u (by omega) (by rw [hv]; exact h)
  rw [hv] at g
  exact (g.pre p hf).pre (exec_clear ..) (Frame.write _ (by omega) _)

end FirstBatch.VI.Counter
