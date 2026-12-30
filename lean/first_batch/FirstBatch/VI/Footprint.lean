import FirstBatch.VI.FootprintGraph

/-!
# VI, §§3.1–3.2. One machine, all input lengths and budgets

`configuration_space` gives an explicit four-field codec.
`class_iff` recovers (1) and (2) on finite sequences of table entries.
`proposition35` couples the space estimate with a finite exact graph.
`budget_graph_iff` and `budget_witness` retain unrestricted soundness as
well as the existential upper bound on rereads for each positive input.
-/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

/-- The space and state-count constants depend only on the fixed machine.
The claimed injective code and a partial inverse are part of the witness. -/
theorem proposition35 (A : Machine) :
    ∃ c d : ℕ, d = c+1 ∧ ∀ n : ℕ,
      ∃ (w : ℕ) (e : A.Config n ↪ Bits w) (decode : Bits w → Option (A.Config n))
        (Q : Type) (_ : Fintype Q) (G : Graph (Fin n) Q),
        w = Nat.clog 2 (A.controls+1) + (Nat.clog 2 (A.W n) + (A.W n + A.W n)) ∧
        (w : ℝ) ≤ c * Real.logb 2 ((n:ℝ)+2) ∧
        (∀ u q, decode u = some q ↔ e q = u) ∧
        ExactGraph A n d G :=
  ⟨coefficient A,coefficient A+1,rfl,fun n =>
    ⟨bits A n,embedding A n,decode A n,States A n,inferInstance,nbp A n,
      rfl,bits_bound A n,decode_iff A n,graph_spec A n⟩⟩

/-- The literal graph version of (1)–(2), with no restriction on accepting
walks other than the single witness required by the last clause. -/
def GraphClauses {Q : Type} (G : Graph (Fin n) Q) (F : Tape n → Prop) (k : ℕ) : Prop :=
  Reliable G F ∧
  (∀ x, F x ↔ ∃ s, Walk G x G.start s G.finish) ∧
  (∀ x, F x → Cheap G k x)

theorem clauses_graph (A : Machine) (K : ℕ → ℕ) (F : Language) :
    Clauses A K F ↔ ∀ n, GraphClauses (nbp A n) (F n) (K n) := by
  constructor
  · intro h
    have e := ((recognizes_iff A K F).mp ((clauses_iff A K F).mp h)).1
    subst F
    intro n
    exact ⟨graph_sound A n,graph_correct A n,
      fun x hx => (graph_budget A n x (K n)).mpr ((h n x).2 hx)⟩
  · intro h n x
    refine ⟨?_,fun hx => (graph_budget A n x (K n)).mp ((h n).2.2 x hx)⟩
    refine ((h n).2.1 x).trans ((graph_correct A n x).symm.trans ?_)
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨π,hπ,_⟩ := (acc_iff A x t).mpr ht
      exact ⟨π,hπ⟩
    · rintro ⟨π,hπ⟩
      exact ⟨_,(acc_iff A x _).mp ⟨π,hπ,rfl⟩⟩

/-- These are the configuration graphs of one fixed table at all n. -/
theorem budget_graph_iff (K : ℕ → ℕ) (F : Language) :
    TapeMachine.Class K F ↔
      ∃ A : Machine, ∀ n, GraphClauses (nbp A n) (F n) (K n) :=
  (class_iff K F).trans (exists_congr (fun A => clauses_graph A K F))

/-- A complete witness for every budget, exposing the very same codec and
finite graph as in Proposition 3.5. -/
theorem budget_witness {K : ℕ → ℕ} {F : Language} (h : TapeMachine.Class K F) :
    ∃ (A : Machine) (c : ℕ), Clauses A K F ∧ ∀ n,
      (bits A n : ℝ) ≤ c * Real.logb 2 ((n:ℝ)+2) ∧
      Function.Injective (encode A n) ∧
      (∀ u q, decode A n u = some q ↔ encode A n q = u) ∧
      ExactGraph A n (c+1) (nbp A n) ∧
      GraphClauses (nbp A n) (F n) (K n) := by
  obtain ⟨A,hA⟩ := (class_iff K F).mp h
  exact ⟨A,coefficient A,hA,fun n =>
    ⟨bits_bound A n,encode_injective A n,decode_iff A n,graph_spec A n,
      (clauses_graph A K F).mp hA n⟩⟩

#print axioms proposition35
#print axioms budget_graph_iff
#print axioms budget_witness
end FirstBatch.VI.Footprint
