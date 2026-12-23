import OrderedCut

/- This formulation demands order only on some accepting run. It already
   excludes equality of the halves. No hypothesis on incompatible paths. -/
namespace Phase7B.Order
open Probe Uniform Phase6B.Boolean Phase6B.Segments

def OnePass : ClassOf := fun f => ∃ P : Program, P.language=f ∧
  ∀ n (x : Tape n), P.language n x → ∃ t, Success P x t ∧ Increasing t

theorem below_RO : Sub OnePass RO := by
  rintro f ⟨P,rfl,h⟩
  refine ⟨P,?_,rfl⟩
  intro n x a
  obtain ⟨t,u,p⟩ := h n x a
  have nd : t.Nodup := p.imp fun {a b} hab eq => Nat.ne_of_lt hab (congrArg Fin.val eq)
  exact ⟨t,u,Nat.le_of_eq ((zero_cost _).mpr nd)⟩

theorem smaller {s : Nat → Nat} (p : Poly s) : ∃ m, s (2*m) < 2^m := by
  obtain ⟨u,_,b⟩ := eventual _ p
  let m := u+1
  have w : 3≤step := by decide
  have h : 2*m/step<m := by
    apply (Nat.div_lt_iff_lt_mul (show 0<step by omega)).mpr
    have j := Nat.mul_le_mul_left m w
    unfold m at *
    omega
  refine ⟨m,Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
    (b (2*m) (by unfold m; omega))) ?_⟩
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) (show 2*m/step+1≤m from h))
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (2*m/step)
  omega

theorem no_pass : ¬OnePass halves := by
  rintro ⟨P,e,h⟩
  obtain ⟨m,b⟩ := smaller (P.poly.add (Poly.konst 1))
  let A := P.system (2*m)
  have ok : A.Correct (halves (2*m)) := by
    intro x
    change P.language _ x ↔ _
    rw [e]
  have okG : Phase6B.Eight.Reliable A.graph (halves (2*m)) :=
    fun x _ w => (ok x).mp ((System.accepted_iff ..).mpr ⟨_,w⟩)
  have cov (x : Tape (2*m)) (hx : halves _ x) :
      ∃ t, Reads A.graph x A.graph.start t A.graph.finish ∧ Blocks m t := by
    obtain ⟨t,u,g⟩ := h _ _ ((ok x).mpr hx)
    exact ⟨_,(System.trace_iff ..).mp u,increasing_blocks t m g⟩
  have bad := cut_lower A.graph okG cov (liftPool (P.states _)) (pool_mem (P.allStates _))
  rw [pool_len] at bad
  exact Nat.not_lt_of_ge bad b

theorem proper : Proper OnePass RO := ⟨below_RO,halves,in_RO.2,no_pass⟩

#print axioms proper
end Phase7B.Order
