import FirstBatch.VI.SweepPrimitive

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Counter/address conversion can be slow. Unit transfers avoid both
an extra head and the assumption that the address bits can be interleaved
on the query track. All of these transitions are silent. -/
open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

variable {c d : Cmd (Aux J)} {w : ℕ} {p u v z : State (Aux J) w}

def whileNZ (test body : Cmd (Aux J)) := test ⨾ .loop again (body ⨾ test)

theorem while_step (a : Run x c p u []) (e : u.aux.2 = false)
    (b : Run x d u v []) (k : Run x (whileNZ c d) v z []) :
    Run x (whileNZ c d) p z [] := by
  obtain ⟨y,t,w,h,h',r⟩ := seq_iff.mp k
  have ⟨et,ew⟩ := List.append_eq_nil_iff.mp r.symm
  subst t w
  exact join a (Run.step (by simp only [again,e]; rfl) (join b h) h')

theorem while_stop (a : Run x c p u []) (e : u.aux.2 = true) :
    Run x (whileNZ c d) p u [] := join a (.stop (by simp [again,e]))

def drain (J i : ℕ) : Cmd (Aux J) :=
  whileNZ (work J i .test) (work J i .sub ⨾ address J .add)

def collect (J i : ℕ) : Cmd (Aux J) :=
  whileNZ (address J .test) (address J .sub ⨾ work J i .add)

theorem drain_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (b : Bool)
    (fit : a + r i < 2^L) :
    Run x (drain J i) (home J h r a b)
      (home J h (Function.update r i 0) (a+r i) true) [] := by
  generalize e : r i = m at fit ⊢
  induction m generalizing r a b with
  | zero =>
    rw [show Function.update r i 0 = r by rw [Function.update_eq_self_iff,e],Nat.add_zero a]
    refine while_stop ?_ rfl
    simpa only [e,decide_true] using test_run hi h x a b (show r i < 2^L by omega)
  | succ m ih =>
    let s := Function.update r i (r i - 1)
    have z : s i = m := by simp [s,e]
    have rest := ih (r:=s) (a:=a+1) false z (by omega)
    rw [show a+1+m = a+(m+1) by omega] at rest
    have drop : Function.update s i 0 = Function.update r i 0 := Function.update_idem ..
    rw [drop] at rest
    have enough : r i < 2^L := by omega
    exact while_step (test_run hi h x a b enough) (by simp [home,e])
      (join (minus_run hi h x a _ enough (by omega)) (addr_plus J h x _ _ (by omega))) rest

theorem collect_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (b : Bool)
    (fit : r i + a < 2^L) :
    Run x (collect J i) (home J h r a b)
      (home J h (Function.update r i (r i + a)) 0 true) [] := by
  induction a generalizing r b with
  | zero =>
    rw [Nat.add_zero (r i),Function.update_eq_self]
    exact while_stop (addr_test J h x r b (Nat.two_pow_pos _)) rfl
  | succ a ih =>
    let s := Function.update r i (r i + 1)
    have z : s i = r i+1 := Function.update_self ..
    have rest := ih (r:=s) false (by rw [z]; omega)
    rw [z,show r i + 1 + a = r i + (a+1) by omega] at rest
    have drop : Function.update s i (r i + (a+1)) =
        Function.update r i (r i + (a+1)) := Function.update_idem ..
    rw [drop] at rest
    have enough : a+1 < 2^L := by omega
    exact while_step (addr_test J h x r b enough) (by simp [home])
      (join (addr_minus J h x r _ enough (by omega)) (plus_run hi h x _ _ (by omega))) rest

#print axioms drain_run
#print axioms collect_run
end FirstBatch.VI.Sweep
