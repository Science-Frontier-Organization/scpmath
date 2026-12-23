import Address

namespace Phase7B
open Classical Phase6B.Frequency Phase6B.Eight Phase6B.Segments Phase6B.Semantic
open Phase6B.Explicit Phase6B.Boolean Phase6B.Ports
noncomputable section

variable {n u p : Nat} {Q : Type}

/- Rename the graph, not the program's choice of a good accepting run. -/
def relabel (e : lengthN u p=n) (G : Graph (Fin n) Q) : Graph (Inputs u p) Q where
  start := G.start
  finish := G.finish
  free := G.free
  edge := fun a i b c => G.edge a (number e i) b c

theorem replay {e : lengthN u p=n} {G : Graph (Fin n) Q} {w : Word (Inputs u p)}
    {q a : Q} {t} (h : Reads (relabel e G) w q t a) :
    Reads G (wordOf e w) q (t.map (number e)) a := by
  induction h with
  | stop => exact .stop _
  | free b _ ih => exact .free b ih
  | @test q r a t j b _ ih =>
    apply Reads.test (q:=r) _ ih
    change G.edge q (number e j) (w (decode e (number e j))) r
    rw [num_inj e _ j (code_back e (number e j))]
    exact b

theorem translate {e : lengthN u p=n} {G : Graph (Fin n) Q}
    {w : Word (Inputs u p)} {q a : Q} {t}
    (h : Reads G (wordOf e w) q t a) :
    Reads (relabel e G) w q (t.map (decode e)) a := by
  induction h with
  | stop => exact .stop _
  | free b _ ih => exact .free b ih
  | @test q r a t j b _ ih =>
    apply Reads.test (q:=r) _ ih
    change G.edge q (number e (decode e j)) (w (decode e j)) r
    rw [code_back]
    exact b

theorem cheap_iff (e : lengthN u p=n) (G : Graph (Fin n) Q)
    (w : Word (Inputs u p)) (k : Nat) :
    Cheap (relabel e G) k w ↔ Cheap G k (wordOf e w) := by
  constructor
  · rintro ⟨t,r,c⟩
    exact ⟨_,replay r,by rwa [cost_map _ (num_inj e)]⟩
  · rintro ⟨t,r,c⟩
    exact ⟨_,translate r,by rwa [cost_map _ (decode_inj e)]⟩

theorem faithful (e : lengthN u p=n) (hp : p<step) (big : den≤n)
    (G : Graph (Fin n) Q) (ok : Reliable G (hard n)) :
    Reliable (relabel e G) target := by
  rw [reliable_iff] at *
  intro w t r
  exact (hard_iff big hp e w).mp (ok _ _ (replay r))

theorem binary_lower (big : den≤n) (G : Graph (Fin n) Q) (ok : Reliable G (hard n))
    (qs : List Q) (pool : ∀ q, q∈qs) (each : ∀ x, hard n x → Cheap G (quota n) x) :
    2^(n/step) < qs.length+quota n := by
  apply Nat.lt_of_not_ge
  intro size
  obtain ⟨u,p,hp,e,h⟩ := shift_transfer big
  apply (h Q (relabel e G) (faithful e hp big G ok) qs pool size).2
  intro w hw
  exact (cheap_iff e G w _).mpr (each _ ((hard_iff big hp e w).mpr hw))

theorem flatten (e : lengthN u p=n) (x : Tape n) :
    wordOf e (asPorts u p x)=x := by
  funext i
  have h := (number e (decode e i)).isLt
  change addr (decode e i) < n at h
  simp only [wordOf,asPorts,bits,dif_pos h]
  exact congrArg x (code_back e i)

def goodWords (e : lengthN u p=n) := (domain u p).map (wordOf e)

theorem positives_binary (e : lengthN u p=n) (hp : p<step) (big : den≤n) :
    (goodWords e).Nodup ∧ 0 < (goodWords e).length ∧
    (∀ x, x∈goodWords e ↔ hard n x) := by
  constructor
  · apply List.pairwise_map.mpr
    apply (positive_nd ..).imp
    intro v w ne h
    apply ne
    have a := congrArg (asPorts u p) h
    simpa only [unflatten] using a
  constructor
  · simpa only [goodWords,List.length_map] using inhabited u p
  · intro x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact (hard_iff big hp e v).mpr ((positive_iff v).mp hv)
    · intro hx
      refine List.mem_map.mpr ⟨asPorts u p x,?_,flatten e x⟩
      exact (positive_iff _).mpr ((hard_iff big hp e _).mp (by rwa [flatten]))

theorem binary_coverage (big : den≤n) :
    ∃ X : List (Tape n), X.Nodup ∧ 0 < X.length ∧ (∀ x, x∈X ↔ hard n x) ∧
      ∀ (Q : Type) (G : Graph (Fin n) Q), Reliable G (hard n) →
        ∀ qs : List Q, (∀ q, q∈qs) → qs.length + quota n ≤ 2^(n/step) →
        2^(509*quota n)*(select X (Cheap G (quota n))).length ≤ X.length := by
  obtain ⟨u,p,hp,e,h⟩ := shift_transfer big
  obtain ⟨nd,pos,character⟩ := positives_binary e hp big
  refine ⟨_,nd,pos,character,?_⟩
  intro Q G ok qs pool size
  have a := (h Q (relabel e G) (faithful e hp big G ok) qs pool size).1
  have c : (select (goodWords e) (Cheap G (quota n))).length ≤
      (select (domain u p) (Cheap (relabel e G) (quota n))).length := by
    rw [←List.length_map (f:=wordOf e)]
    apply list_bound (sel_nd nd _)
    intro x hx
    obtain ⟨hm,b⟩ := sel_mem.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨w,sel_mem.mpr ⟨hw,(cheap_iff e G w _).mpr b⟩,rfl⟩
  unfold goodWords
  rw [List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul_left _ c) a

#print axioms binary_lower
#print axioms binary_coverage
end
end Phase7B
