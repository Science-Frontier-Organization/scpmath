import FirstBatch.I.FlatWalk

/-!
# I, §§1, 2 and 6 — reading the path condition on literal-labelled paths

A path is formed before an input is supplied. Its literal list retains
all tested variables and their polarities and omits free edges. We allow
cycles. Hence an acyclic program need not be unfolded to use the result.
-/

namespace FirstBatch.I.Flat
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit
open Phase6B.Segments Phase6B.Eight Phase6B.Frequency Phase7B
noncomputable section

variable {n : ℕ} {Q : Type}
abbrev Literal (n : ℕ) := Fin n × Bool

inductive Labelled (G : Graph (Fin n) Q) : Q → List (Literal n) → Q → Prop
  | stop (v) : Labelled G v [] v
  | free {v w a l} : G.free v w → Labelled G w l a → Labelled G v l a
  | test {v w a l i b} : G.edge v i b w → Labelled G w l a → Labelled G v ((i,b)::l) a

def Matches (l : List (Literal n)) (x : Tape n) :=
  ∀ i b, (i,b) ∈ l → x i = b

def Consistent (l : List (Literal n)) :=
  ∀ i b c, (i,b) ∈ l → (i,c) ∈ l → b = c

theorem consistent_iff (l : List (Literal n)) :
    Consistent l ↔ ∃ x, Matches l x := by
  constructor
  · intro h
    refine ⟨fun i => decide ((i,true) ∈ l),?_⟩
    intro i b hb
    cases b with
    | false =>
      have e : (i,true) ∉ l := fun c => Bool.false_ne_true (h _ _ _ hb c)
      simp [e]
    | true => simp [hb]
  · rintro ⟨x,h⟩ i b c hb hc
    exact (h _ _ hb).symm.trans (h _ _ hc)

variable {G : Graph (Fin n) Q} {x : Tape n} {p q : Q}
  {l : List (Literal n)} {t : List (Fin n)}

theorem Labelled.reads (h : Labelled G p l q) (e : Matches l x) :
    Reads G x p (l.map Prod.fst) q := by
  induction h with
  | stop p => exact .stop p
  | free a _ ih => exact .free a (ih e)
  | @test p v q l i b a _ ih =>
    refine Reads.test (q := v) ?_ (ih fun j c m => e j c (.tail _ m))
    rw [e i b (.head _)]
    exact a

theorem labelled_iff : Reads G x p t q ↔
    ∃ l, Labelled G p l q ∧ Matches l x ∧ l.map Prod.fst = t := by
  constructor
  · intro h
    induction h with
    | stop p => exact ⟨[],.stop p,(fun _ _ h => by cases h),rfl⟩
    | free a _ ih =>
      obtain ⟨l,b,c,d⟩ := ih
      exact ⟨l,.free a b,c,d⟩
    | @test p v q t i a _ ih =>
      obtain ⟨l,b,c,d⟩ := ih
      refine ⟨_,.test a b,?_,by rw [List.map_cons,d]⟩
      intro j z m
      rcases List.mem_cons.mp m with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rfl
      · exact c _ _ e
  · rintro ⟨l,h,e,rfl⟩
    exact h.reads e

theorem masked_iff {s : Tape n} : Walk G x p s q ↔
    ∃ t, Reads G x p t q ∧ mask t = s := by
  constructor
  · intro h
    induction h with
    | stop v =>
      exact ⟨[],.stop v,by funext i; simp [mask]⟩
    | free a _ ih =>
      obtain ⟨t,b,c⟩ := ih
      exact ⟨_,.free a b,c⟩
    | test a _ ih =>
      obtain ⟨t,b,c⟩ := ih
      refine ⟨_,.test a b,?_⟩
      rw [← c]
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [mask]
  · rintro ⟨t,h,rfl⟩
    exact to_walk h

def Accepts (G : Graph (Fin n) Q) (x : Tape n) :=
  ∃ l, Labelled G G.start l G.finish ∧ Matches l x

def Computes (G : Graph (Fin n) Q) (F : Tape n → Prop) :=
  ∀ x, Accepts G x ↔ F x

/-- Universal over all consistent paths, including those on the same input.
There is no obligation on a list carrying opposite literals. -/
def WeaklyReadOnce (G : Graph (Fin n) Q) :=
  ∀ l, Labelled G G.start l G.finish → Consistent l → (l.map Prod.fst).Nodup

theorem accepts_iff : Accepts G x ↔ ∃ t, Reads G x G.start t G.finish := by
  constructor
  · rintro ⟨l,h,m⟩
    exact ⟨_,h.reads m⟩
  · rintro ⟨t,h⟩
    obtain ⟨l,a,b,_⟩ := labelled_iff.mp h
    exact ⟨l,a,b⟩

theorem computes_iff {F : Tape n → Prop} :
    Computes G F ↔ Reliable G F ∧ ∀ x, F x → Accepts G x := by
  rw [reliable_iff]
  constructor
  · intro h
    exact ⟨fun x t r => (h x).mp (accepts_iff.mpr ⟨t,r⟩),fun x => (h x).mpr⟩
  · rintro ⟨a,b⟩ x
    refine ⟨fun h => ?_,b x⟩
    obtain ⟨t,r⟩ := accepts_iff.mp h
    exact a x t r

theorem weaklyReadOnce_iff :
    WeaklyReadOnce G ↔ ∀ x t, Reads G x G.start t G.finish → t.Nodup := by
  constructor
  · intro w x t r
    obtain ⟨l,h,m,rfl⟩ := labelled_iff.mp r
    exact w l h ((consistent_iff l).mpr ⟨x,m⟩)
  · intro w l h c
    obtain ⟨x,m⟩ := (consistent_iff l).mp c
    exact w _ _ (h.reads m)

theorem noRepeat_of_weaklyReadOnce (w : WeaklyReadOnce G) (a : Accepts G x) :
    NoRepeat G x := by
  obtain ⟨t,r⟩ := accepts_iff.mp a
  exact ⟨t,r,weaklyReadOnce_iff.mp w _ _ r⟩

theorem all_tested (rel : Reliable G (f n)) (r : Reads G x G.start t G.finish) :
    ∀ i, i ∈ t := covers (sensitive_all n) rel r

theorem exact_tests (rel : Reliable G (f n)) (w : WeaklyReadOnce G)
    (a : Labelled G G.start l G.finish) (c : Consistent l) :
    (l.map Prod.fst).Perm (List.finRange n) := by
  obtain ⟨x,h⟩ := (consistent_iff l).mp c
  apply (List.perm_ext_iff_of_nodup (w l a c) (List.nodup_finRange n)).mpr
  exact fun i => iff_of_true (all_tested rel (a.reads h) i) (List.mem_finRange i)

end
end FirstBatch.I.Flat
