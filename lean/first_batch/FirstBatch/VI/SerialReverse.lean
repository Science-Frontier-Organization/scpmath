import FirstBatch.VI.SerialMonitor
import FirstBatch.VI.SerialForward

/-! Recover the local connection algorithm from an arbitrary fixed
deterministic printer. The word index may depend on the input length,
the level, the slot and the requested port. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

namespace Reader
open DetTape
variable {A : Machine} {t : ℕ → List Bool} {w : ℕ → List ℕ} {F I : ℕ → ℕ}

theorem through {f} (h : Poly f) (g : LogMap F) : Poly (fun z => f (F z)) := by
  obtain ⟨d,b⟩ := h
  exact ((g.add (.const 2)).power d).poly.mono (fun z => b (F z))

theorem room (det : Deterministic A) (h : ∀ n, Prints A n (t n))
    (f : LogMap F) (i : LogMap I) :
    ∃ d, ∀ z, F z+2 < base d z ∧ A.bound (F z+2) ≤ base d z ∧
      I z + 1 < base d z ∧ (t (F z)).length < base d z := by
  have m := f.add (.const 2)
  have a := m.poly.add (through A.bound_poly m)
  have b := i.poly.add (through (print_poly det h) f)
  obtain ⟨d,u⟩ := (a.add b).add (Poly.konst 2)
  refine ⟨d,fun z => ?_⟩
  have p := u z
  dsimp only at p
  unfold base
  omega

def start (A : Machine) (d : ℕ) (F I : ℕ → ℕ) (z : ℕ) :=
  save (base d z) (F z+2) (I z+1) 0 (advance A (F z+2) 0)

lemma start_log (A : Machine) (d : ℕ) (f : LogMap F) (i : LogMap I) :
    LogMap (start A d F I) := by
  have m := f.add (.const 2)
  have p := m.combine (W:=advance A) (.const 0) (advance_term A)
  have r := (LogMap.identity.add (.const 2)).power d
  exact (r.mul ((r.mul ((r.mul m).add (i.add (.const 1)))).add (.const 0))).add p

/-- Reading index I(z) in the stream for length F(z) uses logarithmic
space in z. Missing entries have value zero, including all positions
beyond the last complete word. -/
theorem at_log (det : Deterministic A) (h : ∀ n, Prints A n (encode (w n)))
    (f : LogMap F) (i : LogMap I) :
    LogMap (fun z => atWord (w (F z)) (I z)) := by
  obtain ⟨d,b⟩ := room det h f i
  apply Loaded.logMap (Q:=monitor A d) (start_log A d f i)
  intro z
  obtain ⟨hm,hb,hj,hc⟩ := b z
  have t := replay (c:=0) det (h (F z)) hm hb hj (by rwa [Nat.zero_add])
  rw [start,advance_start]
  rwa [Nat.zero_add,tally_encode] at t

end Reader

noncomputable section

variable {A : Machine} {d : ℕ} {C : ℕ → Net} {f : Language}

/-- Values of the original infinite local oracle outside the finite
circuit need not be recoverable. The parsed circuit computes the same
function, and its local algorithm is defined for all query indices. -/
theorem recover (det : Deterministic A) (h : ∀ n, Prints A n (data d (C n)))
    (fit : ∀ n, (C n).inputs ≤ n) :
    Generated (fun n => parse (words d (C n))) := by
  have read {F I : ℕ → ℕ} (f : LogMap F) (i : LogMap I) :=
    Reader.at_log (w:=fun n => words d (C n)) det h f i
  have width := read LogMap.identity (.const 2)
  refine ⟨read LogMap.identity (.const 1),width,?_,fun n => ?_⟩
  · intro q
    apply (Keys.direct_iff _).mpr
    intro N K P I n k p i
    have s := width.comp n
    have l : LogMap (fun z => column q (I z)) := by
      cases q with
      | field a => exact LogMap.const (col a)
      | source => exact (LogMap.const 7).add i
    exact read n ((LogMap.const 3).add
      (((s.add (.const 9)).mul ((s.mul k).add p)).add l))
  · simpa only [inputs] using fit n

theorem to_tapeAC (h : SerialAC f) : TapeAC f := by
  obtain ⟨d,C,T,det,e⟩ := h
  have g := recover det (fun n => (e n).1) (fun n => (e n).2.1)
  refine ⟨d,_,generator_iff.mpr g,fun n x => ?_⟩
  rw [eval_eq x (by omega)]
  exact (e n).2.2 x

theorem tapeAC_iff_serialAC (f : Language) : TapeAC f ↔ SerialAC f :=
  ⟨of_tapeAC,to_tapeAC⟩

#print axioms Reader.at_log
#print axioms tapeAC_iff_serialAC
end
end FirstBatch.VI.Serial
