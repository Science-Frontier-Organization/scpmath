import Guess

/- From arbitrary independent Boolean tables on a simple connected rooted graph
   to the finite successful-address lower bound. Neither the main statement nor
   the unrestricted input definition mentions the encoded promise. -/
namespace Phase6B.FullDag
open Classical Phase6B.Dag Phase6B.Rooted Phase6B.Guard Phase6B.Family
noncomputable section
variable {V Q : Type} (P : V → List V) (z : V) (L : List (Gate V))

def make : Graph (Gate V) := ⟨L,kids P,output P z⟩

def restrict (B : Program Q (Gate V)) : Binary.Machine Q V :=
  ⟨B.start,B.goal,B.test⟩

theorem proper (mem : ∀ x, x ∈ L ↔ Valid P x) (nd : L.Nodup)
    (atleast : 2 ≤ L.length) (r : V → Nat) (ordered : ∀ x, ∀ y ∈ P x, r y < r x)
    (anc : Phase6B.Thrifty.Ancestors (Binary.predecessors P) z) : Proper (make P z L) := by
  refine ⟨atleast,nd,(mem _).mpr (Nat.le_refl _),
    fun x _ => ⟨no_duplicates P x,indegree P x⟩,levels P mem r ordered,?_⟩
  intro d full closed x m
  exact all_connected P z anc d full closed x ((mem x).mp m)

def encode (f : V → Bool) : Input (Gate V) := fun x a => read P f a x

theorem runs (mem : ∀ x, x ∈ L ↔ Valid P x) (B : Program Q (Gate V))
    (f : V → Bool) (s t : Q) : Run (make P z L) B (encode P f) s t ↔
      Bridge.Walk P (restrict B) B.silent f s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | cons step _ ih =>
      rcases step with ⟨x,a,m,e⟩|silent
      · exact .cons (.inl ⟨x,a,(mem x).mp m,e⟩) ih
      · exact .cons (.inr silent) ih
  · intro h
    induction h with
    | refl => exact .refl
    | cons step _ ih =>
      rcases step with ⟨x,a,m,e⟩|silent
      · exact .cons (.inl ⟨x,a,(mem x).mpr m,e⟩) ih
      · exact .cons (.inr silent) ih

theorem reduce (mem : ∀ x, x ∈ L ↔ Valid P x) (B : Program Q (Gate V))
    (ok : Correct (make P z L) B) (hon : Dag.Thrifty (make P z L) B) :
    Binary.solves P (Bridge.mark z (restrict B) B.silent) z ∧
    Binary.honest P (Bridge.mark z (restrict B) B.silent) z := by
  have loc : ∀ f, Local (make P z L) (encode P f) :=
    fun f x _ _ _ eq => depends P f x eq
  have sol : ∀ f, Values (make P z L) (encode P f) (val P f) :=
    fun f x m => evaluates P f x ((mem x).mp m)
  apply Bridge.transfer
  · intro f
    have h := ok _ (loc f) _ (sol f)
    constructor
    · rintro ⟨s,t,i,p,g⟩
      exact h.mp ⟨s,t,i,(runs P z L mem B f s t).mpr p,g⟩
    · intro yes
      obtain ⟨s,t,i,p,g⟩ := h.mpr yes
      exact ⟨s,t,i,(runs P z L mem B f s t).mp p,g⟩
  · intro f yes s i j t x a ini pre valid e post fin
    exact hon _ (loc f) _ (sol f) yes s i j t x a ini ((runs P z L mem B f s i).mpr pre)
      ((mem x).mpr valid) e ((runs P z L mem B f j t).mpr post) fin

#print axioms proper
#print axioms reduce

def Hard {W : Type} (D : Graph W) (k : Nat) :=
    ∀ (R : Type) (B : Program R W) (states : List R), (∀ s, s ∈ states) →
      Correct D B → Dag.Thrifty D B → 2^k < states.length

theorem fixed (r : Nat) (hr : 0 < r) :
    ∃ (W : Type) (D : Graph W), Proper D ∧
      D.nodes.length ≤ Bridge.base*r*r ∧ Hard D (17*r) := by
  obtain ⟨P,z,L,_,order,anc,size,cover,_,_,_,lb⟩ := finite_binary hr
  obtain ⟨U,small,nd,mem,lo⟩ := trim P z cover
  refine ⟨_,make P z U,proper P z U mem nd lo rank order anc,?_,?_⟩
  · exact Nat.le_trans small (Nat.le_trans size (Bridge.size_bound hr _))
  intro R B states all ok th
  obtain ⟨ok',th'⟩ := reduce P z U mem B ok th
  exact lb R (Bridge.mark z (restrict B) B.silent) ok' th' states all

theorem all_sizes :
    ∃ c : Nat, 0 < c ∧ ∀ m : Nat, c ≤ m →
      ∃ (W : Type) (D : Graph W) (k : Nat), Proper D ∧
        D.nodes.length ≤ m ∧ m < c*k*k ∧
        (∀ t, Local D t → ∃ v, Values D t v ∧
          ∀ u, Values D t u → ∀ x ∈ D.nodes, u x = v x) ∧
        (∃ (R : Type) (B : Program R W) (states : List R),
          (∀ s, s ∈ states) ∧ Correct D B ∧ Dag.Thrifty D B) ∧
        Hard D k := by
  refine ⟨Bridge.base,Bridge.positive,?_⟩
  intro m h
  obtain ⟨r,hr,lo,hi⟩ := Bridge.locate Bridge.base Bridge.positive m h
  obtain ⟨W,D,dag,sz,hard⟩ := fixed _ hr
  obtain ⟨B,states,ok,th,sc⟩ := Guess.nonempty dag
  exact ⟨W,D,17*r,dag,Nat.le_trans sz lo,Bridge.rate Bridge.base hr hi,
    evaluate D dag,⟨_,B,states,sc,ok,th⟩,hard⟩

#print axioms fixed
#print axioms all_sizes

end
end Phase6B.FullDag
