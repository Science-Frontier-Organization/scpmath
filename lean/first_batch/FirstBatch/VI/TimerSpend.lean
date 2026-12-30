import FirstBatch.VI.TimerProject
import FirstBatch.VI.TimerErase

/-!
# Compositional bounds on the number of timer increments

The private clock may start at any value. This is needed to nest one
clocked loop inside another and to concatenate clocked computations.
-/
namespace FirstBatch.VI.Counter.Timer
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.VI.Sweep
open Function
variable {k K z n i j m l : ℕ} {x : Tape n} {r s u a b : R}
  {t w : List (Fin n)} {c d : Code}

def Replay (K z : ℕ) (x : Tape n) (c : Code) (r s : R) (t : List (Fin n)) (m : ℕ) : Prop :=
  ∀ {a : R}, Frame z r a → a z + m < K →
    ∃ b w, Exec K x (timed z c) a b w ∧ Frame z s b ∧ w.Sublist t ∧ b z ≤ a z + m

namespace Replay

lemma relax (p : Replay K z x c r s t m) (h : m ≤ l) (g : t.Sublist w) :
    Replay K z x c r s w l := by
  intro a f hk
  obtain ⟨b,u,e,y,hu,hb⟩ := p f (by omega)
  exact ⟨b,u,e,y,hu.trans g,by omega⟩

lemma wrap (p : Replay K z x c r s t m) (h : m ≤ l)
    (g : ∀ {a b u}, Frame z r a → Exec K x (timed z c) a b u → Exec K x (timed z d) a b u) :
    Replay K z x d r s t l := by
  intro a f hk
  obtain ⟨b,u,e,y,hu,hb⟩ := p f (by omega)
  exact ⟨b,u,g f e,y,hu,by omega⟩

lemma seq (p : Replay K z x c r s t m) (q : Replay K z x d s u w l) :
    Replay K z x (.seq c d) r u (t++w) (m+l) := by
  intro a f hk
  obtain ⟨b,t',e,y,ht,hb⟩ := p f (by omega)
  obtain ⟨d,w',g,o,hw,hd⟩ := q y (by omega)
  exact ⟨d,t'++w',.seq e g,o,ht.append hw,by omega⟩

lemma stop (hi : i < z) (h : r i = 0) (m : ℕ) : Replay K z x (.loop i c) r r [] m := by
  intro a f _
  exact ⟨a,[],.stop ((f i hi).trans h),f,.refl _,by omega⟩

lemma step (hi : i < z) (h : r i ≠ 0) (p : Replay K z x c r s t m)
    (q : Replay K z x (.loop i c) s u w l) :
    Replay K z x (.loop i c) r u (t++w) (l+(m+1)) := by
  intro a f hk
  let a' := update a z (a z+1)
  have ea : a' z = a z + 1 := update_self _ _ _
  have tick : Exec K x (.inc z) a a' [] := .inc a z (by omega)
  have f' : Frame z r a' := f.trans (Frame.write _ (Nat.le_refl _) _)
  obtain ⟨b,t',e,y,ht,hb⟩ := p f' (by omega)
  obtain ⟨d,w',g,o,hw,hd⟩ := q y (by omega)
  exact ⟨d,t'++w',.step (by rw [f i hi];exact h) (tick.before e) g,o,
    ht.append hw,by omega⟩

end Replay

def Replays (k K z : ℕ) (x : Tape n) (c : Code) : Prop :=
  ∀ {r s t}, Exec k x c r s t → Valid k z r → Replay K z x c r s t (price k z c)

lemma replay_simple (hk : 1 < k) (hi : i < z) (hc : width c < z)
    (h : Replays k K z x c) {vs : List R}
    (p : Halt.Simple (finish i s) (iteration k x i c) r vs t) (v : Valid k z r) :
    Replay K z x (.loop i c) r s t (vs.length * (price k z c + 1)) := by
  induction p with
  | done e =>
    obtain ⟨rfl,he⟩ := e
    exact Replay.stop hi he _
  | step e _ _ ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact Replay.step hi e.1 (h e.2 v) (ih (preserve hk e.2 hc v))

theorem replays_loop (hk : 1 < k) (hi : i < z) (hc : width c < z)
    (h : Replays k K z x c) : Replays k K z x (.loop i c) := by
  intro r s t e v
  obtain ⟨vs,u,p,l,b⟩ := short e hk hc v
  exact Replay.relax (replay_simple hk hi hc h p v) (Nat.mul_le_mul_right _ l) b

end FirstBatch.VI.Counter.Timer
