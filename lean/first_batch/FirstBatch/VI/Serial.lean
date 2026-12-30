import FirstBatch.VI.SerialReverse
import FirstBatch.VI.SerialUnion

/-!
# VI, §§4–6: uniform circuits in the sequential-output convention

A fixed deterministic generator on unary length n prints the complete
description of a layered circuit, bit by bit. It can be converted back
to a local connection algorithm. Length rescaling preserves the exact
output stream of the generator, not just its evaluation.
-/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

noncomputable section

variable {f : Language} {A : Machine} {C : ℕ → Net} {d : ℕ} {K : ℕ → ℕ}

/-- Reindex a serial printer by *any* logspace length map. This step
does not use K(n) ≤ n, since it only concerns the description strings. -/
theorem reindex (hk : TapeMap K) (det : Deterministic A)
    (h : ∀ n, Prints A n (data d (C n))) :
    ∃ T : Machine, Deterministic T ∧
      (∀ n, Accepted T (ack n) ((data d (C (K n))).map (port n))) ∧
      ∀ n t, Prints T n t ↔ Prints A (K n) t := by
  have read {F I : ℕ → ℕ} (g : LogMap F) (i : LogMap I) :=
    Reader.at_log (w:=fun n => words d (C n)) det h g i
  have width : LogMap (fun n => (C (K n)).slots) := by
    have w := read hk.logMap (LogMap.const 2)
    have e (n) : atWord (words d (C (K n))) 2 = (C (K n)).slots := slots d _
    simpa only [e] using w
  have len : LogMap (fun n => (words d (C (K n))).length) := by
    simp only [word_count]
    exact (LogMap.const 3).add ((width.add (.const 9)).mul (width.mul (.const (d+1))))
  have idx : LogMap (address (fun n => words d (C (K n)))) :=
    Keys.second.select (len.comp Keys.first)
      ((read (hk.logMap.comp Keys.first) Keys.second).add (.const 1)) (.const 0)
  obtain ⟨T,t,u⟩ := compile len idx
  refine ⟨T,t,fun n => (u n).1,fun n p => ?_⟩
  rw [(u n).2 p]
  exact ⟨fun e => e.symm ▸ h (K n),fun e => Writes.unique det e (h (K n))⟩

/-- For a sequential generator the output circuit is the literal
length-K(n) circuit. Its input fit is where global nonincrease enters. -/
theorem serial_prefix (hk : TapeMap K) (le : ∀ n, K n ≤ n)
    (det : Deterministic A) (out : ∀ n, Prints A n (data d (C n)))
    (fit : ∀ n, (C n).inputs ≤ n)
    (h : ∀ n x, (C n).eval x d 0 0 = true ↔ f n x) :
    ∃ T, Presentation (changed K f) d (fun n => C (K n)) T ∧
      ∀ n t, Prints T n t ↔ Prints A (K n) t := by
  obtain ⟨T,t,p,e⟩ := reindex hk det out
  have z := (recover det out fit).prefix hk.logMap le
  obtain ⟨gw,ps⟩ := z.size d
  simp only [slots] at gw ps
  have exact_output (n u) : Prints T n u ↔ u = data d (C (K n)) :=
    (e n u).trans ⟨fun v => Writes.unique det v (out (K n)),fun v => v.symm ▸ out (K n)⟩
  have bits := print_poly (t:=fun n => data d (C (K n))) t
    (fun n => (exact_output n _).mpr rfl)
  have w : Poly (fun n => (words d (C (K n))).length) := by
    have u := (log_count z d).poly
    simpa only [slots,word_count] using u
  have ok (n) (x : Tape n) : (C (K n)).eval x d 0 0 = true ↔ changed K f n x := by
    rw [← Net.eval_prefix _ _ (fit (K n))]
    exact h _ _
  refine ⟨T,⟨t,fun n => (fit _).trans (le n),p,exact_output,fun n i => at_data _ _ i,
    ?_,gw,ps,w,bits,ok,?_,space_bound T⟩,e⟩
  · intro n
    rw [data,decode_encode,word_count,count]
  · intro n u hu x
    rw [(exact_output n u).mp hu,semantics]
    exact ok n x

theorem theorem45_serial (hk : TapeMap K) (le : ∀ n, K n ≤ n) (h : SerialAC f) :
    SerialAC (changed K f) := by
  obtain ⟨d,C,A,det,v⟩ := h
  obtain ⟨_,p,_⟩ := serial_prefix hk le det (fun n => (v n).1)
    (fun n => (v n).2.1) (fun n => (v n).2.2)
  exact p.serial

#print axioms reindex
#print axioms serial_prefix
#print axioms theorem45_serial
end
end FirstBatch.VI.Serial
