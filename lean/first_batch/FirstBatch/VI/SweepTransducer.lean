import FirstBatch.VI.SweepOffline
import FirstBatch.VI.DetTapeOutput

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Conversions of total counter programs computing length maps and
deterministic language recognizers. -/
open Counter

def output (J : ℕ) (c : Code) : Cmd (Aux J) :=
  beginCode J ⨾ lower J c ⨾ drain J 1

theorem output_det (J : ℕ) (c : Code) (det : c.det = true) :
    (output J c).det = true := by
  change (true && ((lower J c).det && true)) = true
  rw [det_lower,det]; rfl

theorem track {J L n w : ℕ} {c : Code} {s : Counter.R}
    (hw : 0 < w) (h : 0 < L) (eq : w = (J+1)*L)
    (room : width c ≤ J) (hj : 1 ≤ J) (fit : n < 2^L)
    (run : Exec (2^L) (n:=n) (fun _ => false) c (init n) s []) :
    ∃ q, Run (n:=n) (fun _ => false) (output J c) (initial J w hw) q [] ∧
      addressOf q.addr = s 1 := by
  subst w
  rw [init_eq J h]
  have m := fit_after h run (fits_init fit) 1
  have dr := drain_run hj h (n:=n) (fun _ => false) false
    (r:=s) (a:=0) (by omega)
  rw [Nat.zero_add] at dr
  exact ⟨_,join (start_run J h _ fit) (join (construct h run (fits_init fit) room) dr),
    binary (fits_address J m)⟩

theorem counter_transducer {K : ℕ → ℕ} {c : Code} (det : c.det = true) (d : ℕ)
    (run : ∀ n k, (n+2)^d ≤ k → ∃ s,
      Exec k (n:=n) (fun _ => false) c (init n) s [] ∧ s 1 = K n) : TapeMap K := by
  let J := max (width c) 1
  let A := table (labels (output J c) (0,false)) (multiplier J d)
  refine ⟨offline A,offline_det (table_det _ _ (output_det _ _ det)),offline_free _,?_⟩
  intro n
  obtain ⟨s,u,f⟩ := run n _ (space d n)
  obtain ⟨q,h,e⟩ := track (span_pos _ _) (span_pos d n) (cells J d n) (le_max_left ..)
    (le_max_right ..) (address_room d n) u
  rw [← f,← e]
  exact produce h

def TapeL : ClassOf := fun f => ∃ A : Machine, Deterministic A ∧ A.family.language = f

theorem tape_L : TapeL = L := by
  funext f
  apply propext
  constructor
  · rintro ⟨A,d,rfl⟩
    obtain ⟨P,g,_,e,_⟩ := DetTape.simulate d
    exact ⟨P,g,e⟩
  · rintro ⟨P,g,rfl⟩
    obtain ⟨A,d,e,_⟩ := reverse_compiler P
    exact ⟨A,d g,e⟩

#print axioms tape_L
#print axioms counter_transducer
end FirstBatch.VI.Sweep
