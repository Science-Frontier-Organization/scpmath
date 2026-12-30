import FirstBatch.VI.CounterDigits

/-! # VI. Total natural-number division and remainder, including zero divisors -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

def divide (rem : Bool) (i : ℕ) : Code :=
  .cond (i+1) (if rem then .skip else clear i)
    (.seq (digitInit i) (.seq (.loop i (digitStep i))
      (if rem then move (i+4) i else move (i+3) i)))

@[simp] lemma det_divide (rem : Bool) (i : ℕ) : (divide rem i).det = true := by
  cases rem <;> rfl

lemma gives_divide (rem : Bool) (r : R) (ha : r i < k) (hb : r (i+1) < k) :
    Gives k x (divide rem i) r i
      (if rem then r i % r (i+1) else r i / r (i+1)) := by
  by_cases hz : r (i+1) = 0
  · cases rem
    · rw [hz,Nat.div_zero]
      exact ⟨_,.zero hz (exec_clear r i),Frame.write r (by omega) _,update_self ..⟩
    · rw [hz,Nat.mod_zero]
      exact ⟨r,.zero hz (.skip _),Frame.refl _ _,rfl⟩
  obtain ⟨s,p,h⟩ := digit_init (x:=x) (i:=i) (r:=r) (Nat.pos_of_ne_zero hz) hb rfl rfl
  obtain ⟨u,q,hf,hq,hr⟩ := digit_loop (x:=x) (Nat.pos_of_ne_zero hz) ha hb h
  cases rem
  · obtain ⟨v,e,hv,he⟩ := gives_move (x:=x) (k:=k) (i:=i) (j:=i+3) u (by omega)
      (by rw [hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha)
    exact ⟨_,.pos hz (p.before (q.before e)),hf.trans hv,he.trans hq⟩
  · obtain ⟨v,e,hv,he⟩ := gives_move (x:=x) (k:=k) (i:=i) (j:=i+4) u (by omega)
      (by rw [hr]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) ha)
    exact ⟨_,.pos hz (p.before (q.before e)),hf.trans hv,he.trans hr⟩

end FirstBatch.VI.Counter
