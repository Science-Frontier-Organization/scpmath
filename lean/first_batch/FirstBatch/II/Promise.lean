import FirstBatch.II.Reject
import FirstBatch.II.Lower

/-! # Proposition 5, including public and private coin costs. -/

namespace FirstBatch.II
variable {ε : ℝ} {a : Expr} {n : ℕ}

/-- Disclosure costs exactly one bit. Testing and explicit rejection both
have positive linear lower bounds and an alphabet-size upper bound. -/
theorem promise_random (ha : a ≠ .B) (hn : 0 < n) (h0 : 0 ≤ ε) (he : ε < 1/2)
    (coins : Coins) :
    Rcost coins ε (disclosed (a.compile.task n)) = 1 ∧
    rate ε * n ≤ (Rcost coins ε (legality (a.compile.task n)) : ℝ) ∧
    Rcost coins ε (legality (a.compile.task n)) ≤
      Rcost coins ε (rejection (a.compile.task n)) ∧
    Rcost coins ε (rejection (a.compile.task n)) ≤ (2*a.depth+1)*n := by
  obtain ⟨x,y,hxy⟩ := a.compile.opposite hn
  have answer := (Expr.disclosed_exact ha n).random h0 coins
  have all := (a.reject_all n).random h0 coins
  have toTest : ∀ b, Random coins ε (rejection (a.compile.task n)) b →
      Random coins ε (legality (a.compile.task n)) b :=
    fun _ h => h.pull id id (fun _ => Option.isSome) rejection_to_legality
  refine ⟨minCost.eq answer (fun _ h => Random.positive hxy h he),?_,?_,minCost.le all⟩
  · exact (Expr.legality_hard ha hn).random_lower h0 he (minCost.spec ⟨_,toTest _ all⟩)
  · exact minCost.le (toTest _ (minCost.spec ⟨_,all⟩))

theorem promise_exact (ha : a ≠ .B) (hn : 0 < n) :
    D (disclosed (a.compile.task n)) = 1 ∧
    n ≤ D (legality (a.compile.task n)) ∧
    D (legality (a.compile.task n)) ≤ D (rejection (a.compile.task n)) ∧
    D (rejection (a.compile.task n)) ≤ (2*a.depth+1)*n := by
  have h := promise_random ha hn (le_refl (0:ℝ)) (by norm_num) .pub
  simpa only [Rcost.zero,rate_zero,one_mul,Nat.cast_le] using h

end FirstBatch.II
