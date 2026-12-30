import FirstBatch.VI.Embed

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

namespace Network
open Circuits Phase7B.Rates


def family (a : Formula) (K : ℕ → ℕ) (n : ℕ) :=
  asNet (emit (K n) (Program.initialEnv (K n)) a) (depth a) n

theorem connect (a : Formula) {K} (w : LogMap K) : Generated (family a K) := by
  refine ⟨LogMap.identity,(LogMap.identity.add (LogMap.const 2)).power (depth a + 1),
    ?_,fun _ => le_rfl⟩
  intro q
  apply (Keys.direct_iff _).mpr
  intro N J P I hN hJ hP hI
  cases q with
  | field q =>
    let e : ℕ → Env := fun v => ⟨N v,P v,J v,fun _ => K (N v)⟩
    exact LogMap.evaluate e hN hP hJ (fun _ => w.comp hN)
      ((direct_terms a (normal.2.2.2 0) (depth a)).1 q)
  | source =>
    let e : ℕ → Env := fun v => ⟨N v,P v,J v,fun _ => I v⟩
    exact LogMap.evaluate e hN hP hJ (fun _ => hI)
      ((direct_terms a len (depth a)).2.2)

/-- In particular the syntactic witnesses in §§5–6 have genuine direct
connections. No description of a sequence of circuits is used as advice. -/
theorem uniform {f} (w : AC f) : UniformAC f := by
  obtain ⟨a,K,p,u,le,ok⟩ := w
  refine ⟨depth a,_,connect a u.log,fun n x => ?_⟩
  unfold family
  rw [asNet_correct (emit_within a (le n) _ le_rfl),emit_eval p]
  exact ok n x

theorem iterate_uniform {K f} (u : LogMap K) (le : ∀ n, K n ≤ n)
    (w : UniformAC f) (j : ℕ) : UniformAC (iter K f j) := by
  induction j with
  | zero => exact w
  | succ j ih => exact theorem45_three u le ih

theorem theorem52_three {h a b K U f} (p : Pair h a b K U)
    (hb : 0 < b) (star : Star h f) (lo : ¬ R h a f) :
    ∃ j, R h b (iter K f j) ∧ ¬ R h a (iter K f j) ∧
      (L f → L (iter K f j)) ∧
      ((∀ n, K n ≤ n) → UniformAC f → UniformAC (iter K f j)) := by
  obtain ⟨j,x,y,z,_⟩ := saturation_witness p hb star lo
  exact ⟨j,x,y,z,fun le w => iterate_uniform p.fst le w j⟩

theorem proposition54_uniform {a b d : ℕ} (ab : a < b) (bd : b ≤ d) {f}
    (hi : NL f) (lo : ¬ At a d f) :
    ∃ h, a ≤ h ∧ h < d ∧ At b d (changed (shrink a h) f) ∧
      ¬ At a d (changed (shrink a h) f) ∧
      (L f → L (changed (shrink a h) f)) ∧
      (UniformAC f → UniformAC (changed (shrink a h) f)) := by
  obtain ⟨h,l,r,u,v,w,_⟩ := proposition54 ab bd hi lo
  exact ⟨h,l,r,u,v,w,theorem45_three (term_length (shrink_ok a h)) (shrink_le l)⟩

theorem uniform_strict {h a b} (s : Strict h a b) :
    Phase7B.Proper (R h a) (R h b) ∧
      ∃ f, L f ∧ UniformAC f ∧ R h b f ∧ ¬ R h a f := by
  obtain ⟨p,f,l,w,u,v⟩ := s
  exact ⟨p,f,l,uniform w,u,v⟩

#print axioms uniform
#print axioms theorem52_three
#print axioms proposition54_uniform
end Network
end
end FirstBatch.VI
