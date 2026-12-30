import FirstBatch.VI.UnaryArithmetic

/-!
# VI, page 9. Unary transducers give logarithmic length programs

The loop simulates a deterministic step, preserving even final
configurations. If the table has no applicable transition, the loop
stays forever at 2. Thus the partial output relation also agrees.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Arithmetic
open Classical
noncomputable section

namespace Unary

variable {Q : Type} [Finite Q] {n : ℕ}

variable {M : TM Q} {d j v : ℕ} {s t : M.State n}

lemma test_eq (M : TM Q) (s : M.State n) :
    test M n (packed M s) = 0 ↔ M.final s.ctrl := by
  rw [test, if_neg (positive M s), if_neg (not_sink M s), back]
  simp [raw, final_iff]

lemma result_eq (M : TM Q) (s : M.State n) :
    result M n (packed M s) = addressOf s.addr := by
  rw [result, back]
  rfl

lemma start_eq (M : TM Q) (n : ℕ) : advance M n 0 = packed M (M.init n) := by
  rw [advance, if_pos rfl, initial_ok M n]
  rfl

lemma target_eq (M : TM Q) (s : M.State n) (a : Row Q) :
    target M n (raw M s) a = packed M (s.go a.2.2) := by
  rw [target, raw_update, packed]

lemma advance_eq (M : TM Q) (s : M.State n) :
    advance M n (packed M s) =
      select (enabled M n (raw M s) (bits (unary n) (raw M s).pos))
        (target M n (raw M s)) (rows M) 0 := by
  rw [advance, if_neg (positive M s), if_neg (not_sink M s), back, unary_read]
  by_cases h : (raw M s).pos < n <;> simp [h,next]

lemma push (hd : M.Det) (h : M.Step (unary n) s t) :
    advance M n (packed M s) = packed M t := by
  obtain ⟨_,e,he,rfl⟩ := h
  let a : Row Q := (s.ctrl, s.see (unary n), e)
  have m : a ∈ rows M := (row_mem M a).mpr he
  have p : enabled M n (raw M s) (bits (unary n) (raw M s).pos) a :=
    (enabled_iff M (unary n) s a).mpr ⟨rfl,rfl⟩
  obtain ⟨b,hb,l,w⟩ := select_first m p (target M n (raw M s))
  have eq := hd _ _ _ _ ((delta_iff M (unary n) s b l).mp hb) he
  rw [advance_eq, w, target_eq, eq]

lemma pull (h : ¬ M.final s.ctrl) (p : advance M n (packed M s) ≠ 2) :
    ∃ t, M.Step (unary n) s t ∧ advance M n (packed M s) = packed M t := by
  rw [advance_eq] at p ⊢
  obtain ⟨a,ha,l,w⟩ := selected p
  exact ⟨s.go a.2.2, ⟨h, a.2.2, (delta_iff M (unary n) s a l).mp ha, rfl⟩,
    w.trans (target_eq M s a)⟩

theorem forward (hd : M.Det) (hb : capacity M n ≤ (n+2)^d)
    (h : M.Outputs n s v) : (program M d).Run n (packed M s) v := by
  have hfit (q : M.State n) : packed M q < (program M d).space n :=
    Nat.lt_of_lt_of_le (fit M q) hb
  induction h with
  | @done q he =>
    rw [← result_eq M q]
    exact .stop (hfit q) ((test_eq M q).mpr he)
  | @step q r v e _ ih =>
    refine .step (hfit q) (mt (test_eq M q).mp e.1) ?_
    change (program M d).Run n (advance M n (packed M q)) v
    rw [push hd e]
    exact ih

lemma avoids_sink (h : (program M d).Run n j v) : j ≠ 2 := by
  induction h with
  | stop _ e =>
    rintro rfl
    simp [program, test] at e
  | step _ _ _ ih =>
    rintro rfl
    exact ih (by simp [program, advance])

theorem backward (h : (program M d).Run n j v) :
    ∀ s : M.State n, j = packed M s → M.Outputs n s v := by
  induction h with
  | stop _ e =>
    rintro s rfl
    change M.Outputs n s (result M n (packed M s))
    rw [result_eq]
    exact .done ((test_eq M s).mp e)
  | step _ e h ih =>
    rintro s rfl
    obtain ⟨t,p,w⟩ := pull (mt (test_eq M s).mpr e) (avoids_sink h)
    exact .step p (ih t w)

theorem exact_output (hd : M.Det) (hb : capacity M n ≤ (n+2)^d) (v : ℕ) :
    (program M d).Run n 0 v ↔ M.Outputs n (M.init n) v := by
  constructor
  · intro h
    cases h with
    | stop _ e => simp [program, test] at e
    | step _ _ h => exact backward h _ (start_eq M n)
  intro h
  have b : 0 < (program M d).space n := Nat.pow_pos (by omega)
  refine .step b (by simp [program, test]) ?_
  change (program M d).Run n (advance M n 0) v
  rw [start_eq]
  exact forward hd hb h

end Unary

variable {Q : Type} [Finite Q] {M : TM Q}

theorem compile_output (hd : M.Det) :
    ∃ A : Loop, ∀ n v, A.Run n 0 v ↔ M.Outputs n (M.init n) v := by
  obtain ⟨d,h⟩ := poly_capacity M
  exact ⟨Unary.program M d, fun n => Unary.exact_output hd (h n)⟩

theorem outputs_logMap {K : ℕ → ℕ} (hd : M.Det)
    (h : ∀ n, M.Outputs n (M.init n) (K n)) : LogMap K := by
  obtain ⟨A,e⟩ := compile_output hd
  exact ⟨A, fun n => (e n _).mpr (h n)⟩

#print axioms compile_output
#print axioms outputs_logMap

end
end FirstBatch.VI.Textbook.TM
