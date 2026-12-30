import FirstBatch.II.Diagram

/-! # Parallel composition identifies the sources and identifies the sinks -/

namespace FirstBatch.II.Diagram

variable {E F I J K : Type} (A : Diagram E) (B : Diagram F)

def join (φ : Pin A.I → Pin K) (ψ : Pin B.I → Pin K) : Arcs (Pin K) (E ⊕ F) where
  tail := Sum.elim (φ ∘ A.graph.tail) (ψ ∘ B.graph.tail)
  head := Sum.elim (φ ∘ A.graph.head) (ψ ∘ B.graph.head)

def pLeft : Pin I → Pin (I ⊕ J)
  | .inl t => .inl t
  | .inr i => .inr (.inl i)

def pRight : Pin J → Pin (I ⊕ J)
  | .inl t => .inl t
  | .inr j => .inr (.inr j)

lemma pLeft_inj : Function.Injective (pLeft : Pin I → Pin (I ⊕ J)) := by
  rintro (x|x) (y|y) <;> simp [pLeft]

lemma pRight_inj : Function.Injective (pRight : Pin J → Pin (I ⊕ J)) := by
  rintro (x|x) (y|y) <;> simp [pRight]

lemma pCommon (x : Pin I) (y : Pin J) (h : pLeft x = pRight y) :
    (x = src ∧ y = src) ∨ (x = dst ∧ y = dst) := by
  rcases x with ((_ | _)|x) <;> rcases y with ((_ | _)|y) <;>
    simp_all [pLeft,pRight,src,dst]

def pRank : Pin (A.I ⊕ B.I) → ℝ
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => A.rank (.inr i)
  | .inr (.inr j) => B.rank (.inr j)

lemma pRank_left (x : Pin A.I) : pRank A B (pLeft x) = A.rank x := by
  rcases x with ((_ | _)|i)
  · exact A.first.symm
  · exact A.last.symm
  · rfl

lemma pRank_right (y : Pin B.I) : pRank A B (pRight y) = B.rank y := by
  rcases y with ((_ | _)|j)
  · exact B.first.symm
  · exact B.last.symm
  · rfl

def parallel : Diagram (E ⊕ F) where
  I := A.I ⊕ B.I
  fin := inferInstance
  graph := A.join B pLeft pRight
  rank := A.pRank B
  first := rfl
  last := rfl
  bounds := by
    rintro ((_ | _)|(i|j))
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact A.bounds _
    · exact B.bounds _
  step := by
    rintro (e|e)
    · simpa only [join,Sum.elim_inl,Function.comp_apply,pRank_left] using A.step e
    · simpa only [join,Sum.elim_inr,Function.comp_apply,pRank_right] using B.step e

lemma parallel_left : Arcs.Lift A.graph (A.parallel B).graph pLeft Sum.inl :=
  ⟨pLeft_inj,fun _ => rfl,fun _ => rfl⟩

lemma parallel_right : Arcs.Lift B.graph (A.parallel B).graph pRight Sum.inr :=
  ⟨pRight_inj,fun _ => rfl,fun _ => rfl⟩

lemma parallel_closed (e : E) (f : F) :
    pLeft (A.graph.head e) ≠ pRight (B.graph.tail f) := by
  intro h
  rcases pCommon _ _ h with a|b
  · exact A.no_into_source _ a.1
  · exact B.no_out_of_sink _ b.2

lemma parallel_closed' (f : F) (e : E) :
    pRight (B.graph.head f) ≠ pLeft (A.graph.tail e) := by
  intro h
  rcases pCommon _ _ h.symm with a|b
  · exact B.no_into_source _ a.2
  · exact A.no_out_of_sink _ b.1

theorem parallel_iff (l : List (E ⊕ F)) :
    (A.parallel B).Accept l ↔
      (∃ m, A.Accept m ∧ l = m.map Sum.inl) ∨
      (∃ m, B.Accept m ∧ l = m.map Sum.inr) := by
  constructor
  · intro h
    rcases l with _|⟨e|e,l⟩
    · exact ((A.parallel B).nonempty h rfl).elim
    · left
      apply (A.parallel_left B).from_first (s := src) (t := dst) (i := e) (l := l) _ h
      rintro i (j|j) he
      · exact ⟨j,rfl⟩
      · exact (A.parallel_closed B i j he).elim
    · right
      apply (A.parallel_right B).from_first (s := src) (t := dst) (i := e) (l := l) _ h
      rintro i (j|j) he
      · exact (A.parallel_closed' B i j he).elim
      · exact ⟨j,rfl⟩
  · rintro (⟨m,hm,rfl⟩|⟨m,hm,rfl⟩)
    · exact (A.parallel_left B).forward hm
    · exact (A.parallel_right B).forward hm

end FirstBatch.II.Diagram
