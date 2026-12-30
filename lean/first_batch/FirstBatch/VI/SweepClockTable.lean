import FirstBatch.VI.SweepSafeLoop

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {n i J L z : ℕ} {x : Tape n} {c : Code} {h : 0 < L} {r : R}

theorem blank_safe {w : ℕ} (hw : 0 < w) (h : 0 < L) (eq : w = (J+1)*L)
    (fit : n < 2^L) (hj : 1 ≤ J) (hz : width c < z) (room : z ≤ J) (x : Tape n) :
    Safe x (program J (timed z c)) (initial J w hw) := by
  subst w
  rw [init_eq J h]
  exact safe_program ((timed_width hz).trans room) hj fit (Stops.timed_all hz room)

theorem build_halts (hz : width c < z) (room : z ≤ J) (hj : 1 ≤ J) (d : ℕ) :
    AllHalt (build J (timed z c) d) := by
  apply table_halts
  intro n x
  exact blank_safe (span_pos ..) (span_pos d n) (cells J d n) (address_room d n) hj hz room x

#print axioms build_halts
end FirstBatch.VI.Sweep
