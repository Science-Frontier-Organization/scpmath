import FirstBatch.II.BinaryGrowth
import FirstBatch.II.Tapes
import FirstBatch.II.Upper

/-! # The binary input assertion of §5.2 in one statement -/

namespace FirstBatch.II
open Filter Topology

/-- Every rational exponent is witnessed by a single machine on pairs of bits.
Its input length is N. The common code length d does not depend on N, the
error parameter or the choice between private and public coins. -/
theorem rational_powers_binary (p q : ℕ) (hp : 0 < p) (hq : p ≤ q) :
    ∃ (a : Expr) (d : ℕ) (C : Code a.compile.X d) (E : Code a.compile.Y d)
        (M : Machine (Bool × Bool) (Option Bool)),
      d = 3*a.depth+1 ∧ 0 < d ∧ Pair a.compile p q ∧
      (∀ N (x y : Word Bool N) b, M.eval (x.val.zip y.val) = some b ↔
        a.compile.codedTask C E N x y b) ∧
      (∀ N : ℕ, d ≤ N →
        let F := a.compile.codedTask C E N
        let k := a.compile.k (N/d)
        SameCost F (a.compile.task (N/d)) ∧ SameCost F (indexTask k) ∧
          D F = k ∧ ∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → ∀ coins : Coins,
            rate ε * k ≤ (tapeCost coins ε F : ℝ) ∧
              (tapeCost coins ε F : ℝ) ≤ rate ε * k + overhead ε * log₂ (k+1)) ∧
      Tendsto (fun N : ℕ => (D (a.compile.codedTask C E N) : ℝ) / (N:ℝ)^((p:ℝ)/q))
        atTop (𝓝 ((d:ℝ)^(-((p:ℝ)/q)))) := by
  obtain ⟨a,ha⟩ := expression_exists p q hp hq
  let d := 3*a.depth+1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨⟨C⟩,⟨E⟩⟩ := a.codes
  obtain ⟨M,hM⟩ := a.compile.binary_machine C E hd
  refine ⟨a,d,C,E,M,rfl,hd,ha,hM,?_,ha.binary_ratio C E hd⟩
  intro N hN F k
  have hn := Nat.div_pos hN hd
  have h := a.compile.coded_local C E hd hN
  have hi := h.trans (a.compile.local_index hn)
  refine ⟨h,hi,a.compile.binary_D C E hd hN,?_⟩
  intro ε hε hhalf coins
  rw [tapeCost_eq]
  exact hi.random_bounds (a.compile.k_pos hn) hε hhalf coins

end FirstBatch.II
