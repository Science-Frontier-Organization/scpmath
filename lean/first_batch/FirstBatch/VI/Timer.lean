import FirstBatch.VI.Counter

/-!
# Syntactic instrumentation of all while loops
The counter z is private to the instrumentation. Every traversal of a
loop body first increments z. Overflow has no successful continuation.
-/

namespace FirstBatch.VI.Counter

def timed (z : ℕ) : Code → Code
  | .skip => .skip
  | .inc i => .inc i
  | .dec i => .dec i
  | .query i => .query i
  | .seq a b => .seq (timed z a) (timed z b)
  | .cond i a b => .cond i (timed z a) (timed z b)
  | .loop i a => .loop i (.seq (.inc z) (timed z a))
  | .pick a b => .pick (timed z a) (timed z b)

theorem timed_det (z : ℕ) (c : Code) : (timed z c).det = c.det := by
  induction c <;> simp [timed,Code.det, *]

end FirstBatch.VI.Counter
