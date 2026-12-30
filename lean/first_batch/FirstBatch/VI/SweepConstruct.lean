import FirstBatch.VI.SweepLower

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

theorem construct {c : Code} {s : R} (h : 0 < L)
    (v : Exec (2^L) x c r s t) (fit : Fits L r) (room : width c ≤ J) :
    Run x (lower J c) (base J h r) (base J h s) t := by
  induction v with
  | skip => exact idles ..
  | inc _ _ b => exact (inc_iff room (fit _) _).mpr ⟨b,rfl,rfl⟩
  | dec => exact dec_run room h x _ _ (fit _)
  | query => exact read_run room h x _ (fit _)
  | seq u _ ih jh =>
    rw [width,max_le_iff] at room
    exact .seq (ih fit room.1) (jh (fit_after h u fit) room.2)
  | zero z _ ih =>
    rw [width,max_le_iff,max_le_iff] at room
    rw [lower,branch_iff room.1 fit,if_pos z]
    exact ih fit room.2.1
  | pos z _ ih =>
    rw [width,max_le_iff,max_le_iff] at room
    rw [lower,branch_iff room.1 fit,if_neg z]
    exact ih fit room.2.2
  | @stop i c r z =>
    rw [width,max_le_iff] at room
    rw [lower,then_iff (test_run room.1 h x 0 false (fit i)) rfl]
    exact (repeat_iff _).mpr (by rw [if_pos z]; exact ⟨rfl,rfl⟩)
  | @step i c r s u t w z v _ ih jh =>
    have ⟨le,g⟩ := max_le_iff.mp room
    rw [lower,then_iff (test_run le h x 0 false (fit i)) rfl]
    apply (repeat_iff _).mpr
    rw [if_neg z]
    exact .seq (ih fit g) (jh (fit_after h v fit) room)
  | left _ ih => exact .left (ih fit (max_le_iff.mp room).1)
  | right _ ih => exact .right (ih fit (max_le_iff.mp room).2)

theorem loop_induction {c : Cmd (Aux J)} {p : State (Aux J) ((J+1)*L)}
    (P : State (Aux J) ((J+1)*L) → State (Aux J) ((J+1)*L) → List (Fin n) → Prop)
    (done : ∀ p, again p.aux (p.see n) = false → P p p [])
    (step : ∀ p s u v w, again p.aux (p.see n) = true → Run x c p s v →
      P s u w → P p u (v ++ w)) (v : Run x (.loop again c) p q t) : P p q t := by
  generalize e : Cmd.loop again c = code at v
  induction v with
  | stop b => cases e; exact done _ b
  | step b u _ _ ih => cases e; exact step _ _ _ _ _ b u (ih rfl)
  | _ => cases e

def Restores (J : ℕ) (h : 0 < L) (x : Tape n) (c : Code) :=
  ∀ {r : R} {q : State (Aux J) ((J+1)*L)} {t}, Fits L r →
    Run x (lower J c) (base J h r) q t →
      ∃ s, Exec (2^L) x c r s t ∧ q = base J h s

theorem restore_loop {c : Code} (hi : i ≤ J) (ih : Restores J h x c) :
    Restores J h x (.loop i c) := by
  intro r q t fit run
  rw [lower,then_iff (test_run hi h x 0 false (fit i)) rfl,repeatBody,seq_iff] at run
  obtain ⟨z,v,w,m,f,rfl⟩ := run
  let P := fun (p y : State (Aux J) ((J+1)*L)) (u : List (Fin n)) =>
    ∀ s, p = checked J i h s → Fits L s →
      ∃ r, Exec (2^L) x (.loop i c) s r u ∧ y = home J h r 0 true
  have st : P (checked J i h r) z v := by
    apply loop_induction P _ _ m
    · intro p e s g fs
      subst p
      have ze : s i = 0 := by simpa [again,checked,home] using e
      exact ⟨s,.stop ze,by simp [checked,ze]⟩
    · intro p y z v w e op cont s g fs
      subst p
      have nz : s i ≠ 0 := by simpa [again,checked,home] using e
      have eq : checked J i h s = base J h s := by simp [checked,base,nz]
      rw [eq,seq_iff] at op
      obtain ⟨_,u,t,l,b,rfl⟩ := op
      obtain ⟨a,run,rfl⟩ := ih fs l
      have fa := fit_after h run fs
      obtain ⟨rfl,rfl⟩ := (exact_iff (test_run hi h x 0 false (fa i)) rfl).mp b
      obtain ⟨out,go,rfl⟩ := cont a rfl fa
      rw [List.append_nil]
      exact ⟨out,.step nz run go,rfl⟩
  obtain ⟨out,go,rfl⟩ := st r rfl fit
  obtain ⟨rfl,rfl⟩ := (exact_iff (reset x _ _) rfl).mp f
  rw [List.append_nil]
  exact ⟨out,go,rfl⟩

#print axioms construct
#print axioms restore_loop
end FirstBatch.VI.Sweep
