import FirstBatch.II.BinaryGrowth
import FirstBatch.II.Grid
import FirstBatch.II.IllustrationOptimal
import FirstBatch.II.IllustrationBinary
import FirstBatch.II.Information
import FirstBatch.II.Tapes
import FirstBatch.II.Shapes
import FirstBatch.II.Graph
import FirstBatch.II.Parity
import FirstBatch.II.PathQueries
import FirstBatch.II.Promise
import FirstBatch.II.Total
import FirstBatch.II.Upper
import FirstBatch.II.Picking

/-!
# Paper II — Rational Powers in Partial Regular Relations

Main statements. The constructions and proofs are in the imported modules.
Positive rational exponents may be supplied without first reducing them.
-/

namespace FirstBatch.II
open Filter Topology

/-- All assertions of Theorem 1 for one fixed finite-alphabet machine.
The hypotheses on the exponent are used in `rational_powers` below. -/
structure TheoremOne (p q : ℕ) (A : Pattern) : Prop where
  alpha : Finite A.X
  beta : Finite A.Y
  regular : ∃ M : Machine (A.X × A.Y) (Option Bool),
    ∀ n (x : Word A.X n) (y : Word A.Y n) b,
      M.eval (x.val.zip y.val) = some b ↔ A.task n x y b
  indexing : ∀ n, 0 < n → SameCost (A.task n) (indexTask (A.k n))
  deterministic : ∀ n, 0 < n → D (A.task n) = A.k n
  bounds : ∀ n : ℕ, 0 < n →
    ⌊(n : ℝ) ^ (1 / (q : ℝ))⌋₊ ^ p ≤ A.k n ∧
    A.k n ≤ ⌊(n : ℝ) ^ ((p : ℝ) / q)⌋₊
  powers : ∀ r : ℕ, 0 < r → A.k (r^q) = r^p
  equivalent : Tendsto (fun n : ℕ => (A.k n : ℝ) / (n : ℝ)^((p : ℝ)/q))
    atTop (𝓝 1)
  randomized : ∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∀ coins : Coins,
      (1-h₂ ε)*A.k n ≤ (Rcost coins ε (A.task n) : ℝ) ∧
      (Rcost coins ε (A.task n) : ℝ) ≤ (1-h₂ ε)*A.k n + C * log₂ (A.k n+1)

theorem overhead_pos {ε : ℝ} (h : 0 ≤ ε) (g : ε < 1/2) : 0 < overhead ε := by
  rcases h.eq_or_lt with rfl | h
  · norm_num [overhead,slope]
  · have := div_pos (slope_pos h g) log_two_pos
    unfold overhead
    positivity

/-- Theorem 1. The witnesses are obtained by the inverse steps of (6). -/
theorem rational_powers (p q : ℕ) (hp : 0 < p) (hq : p ≤ q) :
    ∃ a : Expr, TheoremOne p q a.compile := by
  obtain ⟨a,h⟩ := expression_exists p q hp hq
  refine ⟨a,a.finite.1,a.finite.2,a.compile.synchronous,
    fun _ hn => a.graph_index hn,fun _ hn => a.compile.deterministic hn,
    fun _ hn => h.floor_bounds hn,fun _ hr => h.at_power hr,h.ratio,?_⟩
  intro ε h0 he
  exact ⟨overhead ε,overhead_pos h0 he,fun _ hn coins =>
    (a.graph_index hn).random_bounds (a.compile.k_pos hn) h0 he coins⟩

/-- Corollary 4, including a single synchronous recognizer for edges. -/
theorem conflict_graph (a : Expr) :
    (∀ n : ℕ, 0 < n →
      cliqueNumber (a.compile.task n) = 2^(a.compile.k n) ∧
      fractionalChromatic (a.compile.task n) = (2:ℝ)^(a.compile.k n) ∧
      chromatic (a.compile.task n) = 2^(a.compile.k n)) ∧
    ∃ M : Machine (a.compile.X × a.compile.X) Prop, ∀ n (x y : Word a.compile.X n),
      M.eval (x.val.zip y.val) ↔ Conflict (a.compile.task n) x y :=
  ⟨fun _ hn => a.graph hn,a.compile.reg.edgeMachine⟩

/-- Proposition 5. Together with `rate_pos`, these bounds are uniform linear
bounds for testing and rejection at every fixed per-query error. -/
theorem promise_gap (a : Expr) (ha : a ≠ .B) (n : ℕ) (hn : 0 < n) :
    let F := a.compile.task n
    (D (disclosed F) = 1 ∧ n ≤ D (legality F) ∧ D (legality F) ≤ D (rejection F) ∧
      D (rejection F) ≤ (2*a.depth+1)*n) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → ∀ coins : Coins,
      Rcost coins ε (disclosed F) = 1 ∧
      (1-h₂ ε)*n ≤ (Rcost coins ε (legality F) : ℝ) ∧
      Rcost coins ε (legality F) ≤ Rcost coins ε (rejection F) ∧
      Rcost coins ε (rejection F) ≤ (2*a.depth+1)*n :=
  ⟨promise_exact ha hn,fun _ h e => promise_random ha hn h e⟩

/-- The main randomized estimate for independent tapes with arbitrary
probability laws. The numerical infimum is attained at every length. -/
theorem TheoremOne.randomized_tapes {p q : ℕ} {A : Pattern} (h : TheoremOne p q A)
    {ε : ℝ} (h0 : 0 ≤ ε) (he : ε < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ coins : Coins,
      IsLeast {b | Taped coins ε (A.task n) b} (Rcost coins ε (A.task n)) ∧
      (1-h₂ ε)*A.k n ≤ (tapeCost coins ε (A.task n) : ℝ) ∧
      (tapeCost coins ε (A.task n) : ℝ) ≤ (1-h₂ ε)*A.k n + C * log₂ (A.k n+1) := by
  letI := h.alpha
  letI := h.beta
  obtain ⟨C,hC,hb⟩ := h.randomized ε h0 he
  refine ⟨C,hC,?_⟩
  intro n hn coins
  have hf : Taped coins ε (A.task n) (A.k n) :=
    random_iff_taped.mp (Deterministic.random ((h.indexing n hn).1.exact (index_exact _)) h0 coins)
  rw [tapeCost_eq]
  refine ⟨?_,hb n hn coins⟩
  rw [← tapeCost_eq]
  exact ⟨minCost.spec ⟨_,hf⟩,fun _ h' => minCost.le h'⟩

/-- Proposition 5 with no restriction on the size of the tape spaces. -/
theorem promise_gap_tapes (a : Expr) (ha : a ≠ .B) (n : ℕ) (hn : 0 < n)
    {ε : ℝ} (h0 : 0 ≤ ε) (he : ε < 1/2) (coins : Coins) :
    let F := a.compile.task n
    tapeCost coins ε (disclosed F) = 1 ∧
    (1-h₂ ε)*n ≤ (tapeCost coins ε (legality F) : ℝ) ∧
    tapeCost coins ε (legality F) ≤ tapeCost coins ε (rejection F) ∧
    tapeCost coins ε (rejection F) ≤ (2*a.depth+1)*n := by
  letI := a.finite.1
  letI := a.finite.2
  dsimp only
  rw [tapeCost_eq,tapeCost_eq,tapeCost_eq]
  exact promise_random ha hn h0 he coins

/-- Theorem 1 with the membership of all the constructed shapes in the
finite directed-network model and the identification of the exact costs. -/
theorem rational_powers_networks (p q : ℕ) (hp : 0 < p) (hq : p ≤ q) :
    ∃ a : Expr, TheoremOne p q a.compile ∧
      ∀ n : ℕ, 0 < n → Finite (a.Shapes n) ∧ Nonempty (a.Shapes n) ∧
        IsGreatest (Set.range (fun i => (a.networks n i).cutValue)) (a.compile.k n) ∧
        SameCost (a.compile.task n) (Network.queries (a.networks n)) ∧
        SameCost (Network.queries (a.networks n)) (indexTask (a.compile.k n)) := by
  obtain ⟨a,h⟩ := rational_powers p q hp hq
  exact ⟨a,h,fun n hn => ⟨a.shapes_finite n,a.shapes_nonempty hn,a.maximum_cut hn,
    a.real_queries hn,a.network_index hn⟩⟩

#print axioms rational_powers_networks
#print axioms Information.three_tape_information
#print axioms Information.original_information
#print axioms Information.posterior_event
#print axioms Reduces.information
#print axioms Expr.entropy_lower
#print axioms TheoremOne.randomized_tapes
#print axioms promise_gap_tapes
#print axioms rational_powers
#print axioms Network.path_queries
#print axioms conflict_graph
#print axioms promise_gap
#print axioms Total.no_intermediate

end FirstBatch.II
