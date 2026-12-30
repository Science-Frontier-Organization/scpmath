import FirstBatch.VI.FootprintSpace
import FirstBatch.VI.FootprintRuns

/-! # Proposition 3.5. Literal-edge graphs, with a fresh terminal -/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

variable (A : Machine) (n : ℕ)

abbrev States := Option (A.Config n)
def nbp : Graph (Fin n) (States A n) := (A.system n).graph

/-- The only free edges between configurations are internal moves and
zero answers to out-of-bounds queries. A valid address always labels a
literal edge. A final control has a free edge to the fresh sink. -/
theorem edges :
    let G := nbp A n
    G.start = some (A.start n) ∧ G.finish = none ∧
    (∀ p q, G.free (some p) (some q) ↔
      A.goes n p none q ∨ (n ≤ addressOf p.2.2.2 ∧ A.goes n p (some false) q)) ∧
    (∀ p i b q, G.edge (some p) i b (some q) ↔
      addressOf p.2.2.2 = i.val ∧ A.goes n p (some b) q) ∧
    (∀ p, G.free (some p) none ↔ A.accepts n p) ∧
    (∀ p i b, ¬G.edge p i b none) ∧
    (∀ q, ¬G.free none q) ∧ (∀ i b q, ¬G.edge none i b q) := by
  exact ⟨rfl,rfl,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,
    fun _ => Iff.rfl,fun p _ _ => by cases p <;> exact id,
    fun _ => id,fun _ _ _ => id⟩

theorem exact_states :
    Fintype.card (States A n) =
      (A.controls+1) * (A.W n * (2^(A.W n) * 2^(A.W n))) + 1 := by
  change Fintype.card (Option (A.Config n)) = _
  rw [Fintype.card_option,exact_count]

/-- The archival enumeration is a bijective list of the graph states, so
its length also counts distinct states. -/
theorem enumeration :
    let qs := liftPool (A.pool n)
    qs.length = Fintype.card (States A n) ∧ qs.Nodup ∧ ∀ q, q ∈ qs := by
  intro qs
  have all : ∀ q, q ∈ qs := pool_mem (A.complete n)
  have hc : qs.length = Fintype.card (States A n) :=
    (A.compile n).1.trans (exact_states A n).symm
  refine ⟨hc,?_,all⟩
  classical
  have he : qs.toFinset = Finset.univ := by ext q; simp [all q]
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (qs : Multiset (States A n)))).mp
  change qs.toFinset.card = qs.length
  rw [he,Finset.card_univ,hc]

theorem exact_trace (x : Tape n) (t : List (Fin n)) :
    accepting A x t ↔
      Reads (nbp A n) x (nbp A n).start t (nbp A n).finish :=
  System.trace_iff (A.system n) x (A.start n) t

theorem path_iff (x : Tape n) (t : List (Fin n)) :
    (∃ π, acc A x π ∧ queries A n π = t) ↔
      Reads (nbp A n) x (nbp A n).start t (nbp A n).finish :=
  (acc_iff A x t).trans (exact_trace A n x t)

theorem graph_budget (x : Tape n) (u : ℕ) :
    Cheap (nbp A n) u x ↔ ∃ π, acc A x π ∧ (rereads (queries A n π)).card ≤ u := by
  constructor
  · rintro ⟨t,h,hc⟩
    obtain ⟨π,hπ,rfl⟩ := (path_iff A n x t).mpr h
    exact ⟨π,hπ,(rereads_card _).trans_le hc⟩
  · rintro ⟨π,hπ,hc⟩
    exact ⟨_,(path_iff A n x _).mp ⟨π,hπ,rfl⟩,(rereads_card _).symm.trans_le hc⟩

theorem graph_correct (x : Tape n) :
    A.family.language n x ↔ ∃ s, Walk (nbp A n) x (nbp A n).start s (nbp A n).finish :=
  System.accepted_iff (A.system n) x

theorem graph_sound : Reliable (nbp A n) (A.family.language n) :=
  fun x s w => (graph_correct A n x).mpr ⟨s,w⟩

/-- All properties of the graph are simultaneous and independent of the
budget. In particular soundness quantifies over every accepting walk. -/
structure ExactGraph (d : ℕ) {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) : Prop where
  count : Fintype.card Q =
    (A.controls+1) * (A.W n * (2^(A.W n) * 2^(A.W n))) + 1
  polynomial : Fintype.card Q ≤ (n+2)^d
  distinct : G.start ≠ G.finish
  sink : (∀ q, ¬G.free G.finish q) ∧ ∀ i b q, ¬G.edge G.finish i b q
  reliable : Reliable G (A.family.language n)
  accepted : ∀ x, A.family.language n x ↔ ∃ s, Walk G x G.start s G.finish
  trace_equiv : ∀ x t, (A.system n).Run x (A.start n) t ↔ Reads G x G.start t G.finish
  paths : ∀ x t, (∃ π, acc A x π ∧ queries A n π = t) ↔ Reads G x G.start t G.finish
  budget : ∀ x u, Cheap G u x ↔ ∃ π, acc A x π ∧ (rereads (queries A n π)).card ≤ u

theorem graph_spec : ExactGraph A n (coefficient A+1) (nbp A n) :=
  ⟨exact_states A n,graph_limit A n,by exact Option.some_ne_none _,
    ⟨fun _ => id,fun _ _ _ => id⟩,graph_sound A n,graph_correct A n,
    exact_trace A n,path_iff A n,graph_budget A n⟩

end FirstBatch.VI.Footprint
