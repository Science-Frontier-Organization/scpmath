import FirstBatch.VI.SweepClock

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {n i J L z : ℕ} {x : Tape n} {c : Code} {h : 0 < L} {r : R}

def Stops (J : ℕ) (h : 0 < L) (x : Tape n) (c : Code) :=
  ∀ {r : R}, Fits L r → Safe x (lower J c) (base J h r)

theorem Stops.seq {d : Code} (le : width c ≤ J) (sa : Stops J h x c) (sb : Stops J h x d) :
    Stops J h x (.seq c d) := by
  intro r fit
  refine Safe.seq (sa fit) ?_
  intro u t w
  obtain ⟨s,v,rfl⟩ := restores c le fit w
  exact sb (fit_after h v fit)

theorem halt_loop (hi : i ≤ J) (hc : width c ≤ J) (s : Stops J h x c)
    (clock : ∀ r s t, Exec (2^L) x c r s t → r z < s z) (fit : Fits L r) :
    Safe x (.loop again (lower J c ⨾ work J i .test)) (checked J i h r) := by
  generalize eq : 2^L - r z = b
  induction b using Nat.strong_induction_on generalizing r with
  | h b ih =>
    by_cases zero : r i = 0
    · exact Safe.stop (by simp [checked,again,home,zero])
    have nz : checked J i h r = base J h r := by simp [checked,base,home,zero]
    rw [nz]
    apply Safe.step (by rfl)
    · refine Safe.seq (s fit) ?_
      intro p t v
      obtain ⟨y,m,rfl⟩ := restores c hc fit v
      exact (test_run hi h x 0 false (fit_after h m fit i)).safe rfl
    · intro p t w
      obtain ⟨q,u,v,l,m,rfl⟩ := seq_iff.mp w
      obtain ⟨y,e,rfl⟩ := restores c hc fit l
      have fy := fit_after h e fit
      obtain ⟨rfl,rfl⟩ := (exact_iff (test_run hi h x 0 false (fy i)) rfl).mp m
      have big := clock _ _ _ e
      have le := fy z
      exact ih (2^L-y z) (by omega) fy rfl

theorem Stops.loop (hi : i ≤ J) (hc : width c ≤ J) (s : Stops J h x c)
    (clock : ∀ r s t, Exec (2^L) x c r s t → r z < s z) :
    Stops J h x (.loop i c) := by
  intro r fit
  apply Safe.after (test_run hi h x 0 false (fit i)) rfl
  exact Safe.seq (halt_loop hi hc s clock fit) (fun _ _ _ => .act ..)

theorem Stops.timed_all (hz : width c < z) (room : z ≤ J) : Stops J h x (timed z c) := by
  induction c with
  | skip => exact fun _ => .act ..
  | inc i => exact fun _ => inc_safe (hz.le.trans room) h x _
  | dec i =>
    intro r fit
    exact (dec_run (hz.le.trans room) h x 0 false (fit i)).safe rfl
  | query i =>
    intro r fit
    exact (read_run (hz.le.trans room) h x false (fit i)).safe rfl
  | seq a b ih jh =>
    obtain ⟨l,m⟩ := max_lt_iff.mp hz
    exact Stops.seq ((timed_width l).trans room) (ih l) (jh m)
  | pick a b ih jh =>
    obtain ⟨l,m⟩ := max_lt_iff.mp hz
    intro r fit
    exact .pick (ih l fit) (jh m fit)
  | cond i a b ih jh =>
    rw [width,max_lt_iff,max_lt_iff] at hz
    intro r fit
    exact branch_safe (hz.1.le.trans room) fit (ih hz.2.1 fit) (jh hz.2.2 fit)
  | loop i a ih =>
    obtain ⟨hi,le⟩ := max_lt_iff.mp hz
    have inc : Stops J h x (.inc z) := fun _ => inc_safe room h x _
    intro r fit
    exact Stops.loop (c:=.seq (.inc z) (timed z a)) (z:=z) (hi.le.trans room) (max_le room ((timed_width le).trans room))
      (Stops.seq (c:=.inc z) room inc (ih le)) (fun _ _ _ v => clock_progress le v) fit

theorem safe_program (le : width c ≤ J) (j : 1 ≤ J) (fit : n < 2^L) (s : Stops J h x c) :
    Safe x (program J c) (base J h (fun _ => 0)) := by
  apply Safe.after (start_run J h x fit) rfl
  refine Safe.seq (s (fits_init fit)) ?_
  intro q t a
  obtain ⟨u,v,rfl⟩ := restores c le (fits_init fit) a
  exact branch_safe j (fit_after h v (fits_init fit)) (.fail _) (.act ..)

#print axioms Stops.timed_all
#print axioms safe_program
end FirstBatch.VI.Sweep
