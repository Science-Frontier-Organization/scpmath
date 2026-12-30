import FirstBatch.I.Combinatorics
import FirstBatch.VI.Wider

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Phase6B Phase6B.Semantic Phase6B.Ports Phase6B.Explicit
open Phase6B.Segments Phase6B.Eight Phase6B.Frequency Phase6B.Volume Phase6B.Triangle
open Classical FirstBatch.I FirstBatch.I.Flat

theorem cheap_zero_iff {I Q : Type} (G : Graph I Q) (x : Word I) :
    Cheap G 0 x ↔ NoRepeat G x := by
  simp only [Cheap, NoRepeat, Nat.le_zero, zero_cost]

theorem program_bound {Q : Type} {qs : List Q} (all : ∀ q, q ∈ qs) :
    Finite Q ∧ Nat.card Q ≤ qs.length := by
  have h : Function.Surjective qs.get := by
    intro q
    exact List.mem_iff_get.mp (all q)
  exact ⟨Finite.of_surjective _ h,by simpa using Nat.card_le_card_of_surjective qs.get h⟩

/-- Appendix A, including general predicates, the cardinality hypothesis
for all finite programs and the ordinary binomial sum. -/
theorem theoremA1 {I Q : Type} [Finite I] [Finite Q] {F : Word I → Prop}
    {X : List (Word I)} {S z k : ℕ} (nd : X.Nodup)
    (base : ∀ (Q' : Type) [Finite Q'] (H : Graph I Q'), Reliable H F →
      Nat.card Q' ≤ S → z * (select X (Cheap H 0)).length ≤ X.length)
    (G : Graph I Q) (ok : Reliable G F) (small : Nat.card Q + k ≤ S) :
    z * (select X (Cheap G k)).length ≤
      2^k * (∑ i ∈ Finset.range (k+1), (Nat.card I).choose i) * X.length := by
  have cv : Covers F X S z := by
    intro Q' H good qs all sm
    obtain ⟨fin,le⟩ := program_bound all
    have e : Cheap H 0 = NoRepeat H := funext fun x => propext (cheap_zero_iff H x)
    rw [← e]
    exact base Q' H good (le.trans sm)
  obtain ⟨xs,full,len⟩ := pool I
  obtain ⟨qs,all,eq⟩ := pool Q
  rw [← binomial_volume,mul_comm (2^k),←len]
  exact transfer nd cv xs full k G ok qs all (eq.symm ▸ small)

variable {n k : ℕ} {Q : Type} [Finite Q]

def positiveSize (n : ℕ) := Nat.card {x : Tape n // hard n x}
def hitSize (G : Graph (Fin n) Q) (k : ℕ) :=
  Nat.card {x : Tape n // hard n x ∧ Cheap G k x}

theorem large_enough (h : den ≤ n) : 2*step+1 ≤ n := by
  unfold den at h
  have := step_pos
  omega

omit [Finite Q] in
theorem hits_binary (big : den ≤ n) {u p : ℕ} (hp : p < step) (e : lengthN u p = n)
    (G : Graph (Fin n) Q) (k : ℕ) :
    hitSize G k = (select (domain u p) (Cheap (relabel e G) k)).length := by
  have st : ∀ w, hard n (wordOf e w) ∧ Cheap G k (wordOf e w) ↔
      target w ∧ Cheap (relabel e G) k w :=
    fun w => and_congr (hard_iff big hp e w) (cheap_iff e G w k).symm
  refine (flat_card e _ _ st).trans (list_card _ _ (sel_nd (positive_nd ..) _) ?_)
  intro w
  rw [sel_mem]
  exact and_congr_left' (positive_iff w)

theorem pos_binary (big : den ≤ n) : positiveSize n = Y n :=
  Nat.card_congr <| Equiv.subtypeEquivRight (coincide big)

theorem propositionA2 (big : den ≤ n) (G : Graph (Fin n) Q) (ok : Reliable G (hard n))
    (small : Nat.card Q + quota n ≤ 2^(n/step)) :
    0 < positiveSize n ∧ 2^(509*quota n) * hitSize G (quota n) ≤ positiveSize n ∧
      ¬ (∀ x, hard n x → Cheap G (quota n) x) := by
  obtain ⟨u,p,hp,e,cap⟩ := shift_transfer big
  obtain ⟨qs,all,len⟩ := pool Q
  obtain ⟨bound,miss⟩ := cap Q (relabel e G) (faithful e hp big G ok) qs all (len.symm ▸ small)
  rw [pos_binary big,hits_binary big hp e]
  refine ⟨Y_pos _,(Y_eq_domain (large_enough big) hp e).symm ▸ bound,?_⟩
  intro each
  exact miss fun x hx => (cheap_iff e G x _).mpr (each _ ((hard_iff big hp e x).mpr hx))

theorem theorem61 : L hard ∧ Circuits.UniformAC hard ∧
    ∀ n, den ≤ n → ∀ (Q : Type) [Finite Q] (G : Graph (Fin n) Q), Reliable G (hard n) →
      (∀ x, hard n x → Cheap G (quota n) x) → 2^(n/step) < Nat.card Q + quota n := by
  exact ⟨Verifier.in_L,hard_ac,fun _ big _ _ G ok each =>
    lt_of_not_ge (fun small => (propositionA2 big G ok small).2.2 each)⟩

#print axioms theoremA1
#print axioms propositionA2
#print axioms theorem61
end
end FirstBatch.VI
