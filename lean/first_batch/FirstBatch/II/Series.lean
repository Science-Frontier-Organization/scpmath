import FirstBatch.II.Parallel

/-! # Series composition identifies exactly one pair of vertices -/

namespace FirstBatch.II.Diagram

variable {E F I J : Type} (A : Diagram E) (B : Diagram F)

abbrev Chain (I J : Type) := Unit ⊕ I ⊕ J

def junction : Pin (Chain I J) := .inr (.inl ())

def sLeft : Pin I → Pin (Chain I J)
  | .inl false => src
  | .inl true => junction
  | .inr i => .inr (.inr (.inl i))

def sRight : Pin J → Pin (Chain I J)
  | .inl false => junction
  | .inl true => dst
  | .inr j => .inr (.inr (.inr j))

lemma sLeft_inj : Function.Injective (sLeft : Pin I → Pin (Chain I J)) := by
  rintro ((_ | _)|x) ((_ | _)|y) <;> simp [sLeft,src,junction]

lemma sRight_inj : Function.Injective (sRight : Pin J → Pin (Chain I J)) := by
  rintro ((_ | _)|x) ((_ | _)|y) <;> simp [sRight,dst,junction]

lemma sCommon (x : Pin I) (y : Pin J) (h : sLeft x = sRight y) :
    x = dst ∧ y = src := by
  rcases x with ((_ | _)|x) <;> rcases y with ((_ | _)|y) <;>
    simp_all [sLeft,sRight,src,dst,junction]

noncomputable def sRank : Pin (Chain A.I B.I) → ℝ
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl _) => 1/2
  | .inr (.inr (.inl i)) => A.rank (.inr i) / 2
  | .inr (.inr (.inr j)) => (1 + B.rank (.inr j)) / 2

lemma sRank_left (x : Pin A.I) : sRank A B (sLeft x) = A.rank x / 2 := by
  rcases x with ((_ | _)|i)
  · change 0 = A.rank src / 2
    rw [A.first,zero_div]
  · change 1/2 = A.rank dst / 2
    rw [A.last]
  · rfl

lemma sRank_right (y : Pin B.I) : sRank A B (sRight y) = (1 + B.rank y) / 2 := by
  rcases y with ((_ | _)|j)
  · change 1/2 = (1 + B.rank src) / 2
    rw [B.first,add_zero]
  · change 1 = (1 + B.rank dst) / 2
    rw [B.last]
    linarith
  · rfl

noncomputable def series : Diagram (E ⊕ F) where
  I := Chain A.I B.I
  fin := inferInstance
  graph := A.join B sLeft sRight
  rank := A.sRank B
  first := rfl
  last := rfl
  bounds := by
    rintro ((_ | _)|(_|(i|j)))
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · change (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1
      constructor <;> linarith
    · simp only [sRank]
      constructor <;> linarith [(A.bounds (.inr i)).1,(A.bounds (.inr i)).2]
    · simp only [sRank]
      constructor <;> linarith [(B.bounds (.inr j)).1,(B.bounds (.inr j)).2]
  step := by
    rintro (e|e)
    · simp only [join,Sum.elim_inl,Function.comp_apply,sRank_left]
      linarith [A.step e]
    · simp only [join,Sum.elim_inr,Function.comp_apply,sRank_right]
      linarith [B.step e]

lemma series_left : Arcs.Lift A.graph (A.series B).graph sLeft Sum.inl :=
  ⟨sLeft_inj,fun _ => rfl,fun _ => rfl⟩

lemma series_right : Arcs.Lift B.graph (A.series B).graph sRight Sum.inr :=
  ⟨sRight_inj,fun _ => rfl,fun _ => rfl⟩

lemma series_prefix {l : List (E ⊕ F)} (h : (A.series B).Accept l) :
    ∃ m k, A.Accept m ∧ (A.series B).graph.Trip junction dst k ∧ l = m.map Sum.inl ++ k := by
  refine (A.series_left B).split (s := src) (t := dst) (z := dst) ?_ ?_ h
  · rintro v (e|e) he
    · exact Or.inr ⟨e,rfl⟩
    · exact Or.inl (sCommon v (B.graph.tail e) he).1
  · intro v hv
    exact terminals (sCommon v (dst : Pin B.I) hv).2.symm

lemma series_suffix {k : List (E ⊕ F)} (h : (A.series B).graph.Trip junction dst k) :
    ∃ n, B.Accept n ∧ k = n.map Sum.inr := by
  have hc : ∀ v i, sRight v = (A.series B).graph.tail i → ∃ j, i = Sum.inr j := by
    rintro v (e|e) he
    · exact (A.no_out_of_sink _ (sCommon (A.graph.tail e) v he.symm).1).elim
    · exact ⟨e,rfl⟩
  exact (A.series_right B).back (s := src) (t := dst) (fun _ => hc _) (hc _) h

theorem series_iff (l : List (E ⊕ F)) :
    (A.series B).Accept l ↔
      ∃ m n, A.Accept m ∧ B.Accept n ∧ l = m.map Sum.inl ++ n.map Sum.inr := by
  constructor
  · intro h
    obtain ⟨m,k,hm,hk,h⟩ := A.series_prefix B h
    obtain ⟨n,hn,rfl⟩ := A.series_suffix B hk
    exact ⟨m,n,hm,hn,h⟩
  · rintro ⟨m,n,hm,hn,rfl⟩
    exact Arcs.trip_append ((A.series_left B).forward hm) ((A.series_right B).forward hn)

end FirstBatch.II.Diagram
