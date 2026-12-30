import FirstBatch.VI.SerialTable

/-! The sequential-output convention and the direct-to-sequential
direction. The sequential definition only quantifies over a finite
deterministic table, the depth and the circuits it actually writes.
There is no length-dependent advice or assumption of local access. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

noncomputable section

def SerialAC (f : Language) : Prop :=
  ∃ (d : ℕ) (C : ℕ → Net) (A : Machine), Deterministic A ∧
    ∀ n, Prints A n (data d (C n)) ∧ (C n).inputs ≤ n ∧
      ∀ x, (C n).eval x d 0 0 = true ↔ f n x

/-- Exact output, used-input bound, size bounds on the wire and gate
tables, word and bit counts, decoded semantics and a logarithmic bound
on every writable configuration, all for a single fixed generator. -/
structure Presentation (f : Language) (d : ℕ) (C : ℕ → Net) (A : Machine) : Prop where
  det : Deterministic A
  fit : ∀ n, (C n).inputs ≤ n
  exact_ports : ∀ n, Accepted A (ack n) ((data d (C n)).map (port n))
  exact_output : ∀ n t, Prints A n t ↔ t = data d (C n)
  exact_words : ∀ n i, i < count d (C n).slots →
    (decode (data d (C n)))[i]? = some (entry d (C n) i)
  word_length : ∀ n, (decode (data d (C n))).length =
    3 + ((C n).slots + 9) * ((C n).slots*(d+1))
  gates : Poly (fun n => (d+1)*(C n).slots)
  ports : Poly (fun n => ((d+1)*(C n).slots)*((C n).slots+2))
  words_poly : Poly (fun n => (words d (C n)).length)
  bits_poly : Poly (fun n => (data d (C n)).length)
  correct : ∀ n x, (C n).eval x d 0 0 = true ↔ f n x
  decoded : ∀ n t, Prints A n t → ∀ x : Tape n, run (decode t) x = true ↔ f n x
  space : ∀ n, (Footprint.bits A (n+2) : ℝ) ≤
    2 * Footprint.coefficient A * Real.logb 2 ((n:ℝ)+2)

variable {f : Language} {d : ℕ} {C : ℕ → Net} {A : Machine}

theorem Presentation.serial (h : Presentation f d C A) : SerialAC f :=
  ⟨d,C,A,h.det,fun n => ⟨(h.exact_output n _).mpr rfl,h.fit n,h.correct n⟩⟩

theorem present (g : Generated C) (h : ∀ n x, (C n).eval x d 0 0 = true ↔ f n x) :
    ∃ A, Presentation f d C A := by
  have len : LogMap (fun n => (words d (C n)).length) := by
    simp only [word_count]
    exact log_count g d
  obtain ⟨T,t,p⟩ := compile len (log_address g d)
  obtain ⟨gates,ports⟩ := g.size d
  obtain ⟨w,b⟩ := sizes g d
  refine ⟨T,t,g.fit,fun n => (p n).1,fun n => (p n).2,fun n i => at_data _ _ i,?_,
    gates,ports,w,b,h,?_,space_bound T⟩
  · intro n
    rw [data,decode_encode,word_count,count]
  · intro n t print x
    have e : t = data d (C n) := ((p n).2 t).mp print
    rw [e,semantics]
    exact h n x

theorem tapeAC_presentation (h : TapeAC f) :
    ∃ d C T, Presentation f d C T := by
  obtain ⟨d,C,g,e⟩ := h
  obtain ⟨T,u⟩ := present (generator_iff.mp g) e
  exact ⟨d,C,T,u⟩

theorem of_tapeAC (h : TapeAC f) : SerialAC f := by
  obtain ⟨_,_,_,p⟩ := tapeAC_presentation h
  exact p.serial

/-- Theorem 4.5(3) with literal reuse of the unmodified circuit and
its entire bit string. The new generator has no access to x. -/
theorem prefix_presentation {K} (hk : TapeMap K) (le : ∀ n, K n ≤ n) (g : Generator C)
    (h : ∀ n x, (C n).eval x d 0 0 = true ↔ f n x) :
    ∃ A, Presentation (changed K f) d (fun n => C (K n)) A := by
  have u := generator_iff.mp g
  apply present (u.prefix hk.logMap le)
  intro n x
  rw [← Net.eval_prefix _ _ (u.fit (K n))]
  exact h _ _

#print axioms tapeAC_presentation
#print axioms prefix_presentation
end
end FirstBatch.VI.Serial
