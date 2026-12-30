import FirstBatch.I.Combinatorics

/-! # I, §§3–4 — interpolation, private certificates and exact domains

The numbered list results give the finite-set statements here. To treat a
map defined just on X, we use its fibres as tags. No value of the codomain
is needed off X, even when both X and the codomain are empty. -/

namespace FirstBatch.I
open Phase6B.Semantic Phase6B.Triangle Phase6B.Shift Phase6B.Seeds
open Classical
noncomputable section

variable {m d D l n s : ℕ}

private theorem seed_card (m D l : ℕ) :
    Nat.card (Seed m D l) = (seeds m D l).length := by
  rw [seed_len]
  simp [Seed, Bits, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.pow_mul]

/-- Lemma 6 with arbitrary prescribed outputs indexed by the distinct
points. For any D ≥ d the uniform probability of each fibre, including
the all-zero fibre, is the ratio of two finite cardinalities. -/
theorem lemma6_indexed (x : Fin d → Bits m) (hx : Function.Injective x)
    (y : Fin d → Bits l) (hD : d ≤ D) :
    (∃ a : Seed m d l, ∀ i, sample a (x i) = y i) ∧
    (Nat.card {a : Seed m D l // ∀ i, sample a (x i) = y i} : ℝ) /
      Nat.card (Seed m D l) = ((2:ℝ)^(l*d))⁻¹ ∧
    (Nat.card {a : Seed m D l // ∀ i, sample a (x i) = zeroBits l} : ℝ) /
      Nat.card (Seed m D l) = ((2:ℝ)^(l*d))⁻¹ := by
  have nd : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx
  have len : (List.ofFn x).length = d := List.length_ofFn
  obtain ⟨hi,hf,_⟩ := lemma6 nd len hD l
  have fibre (v : Fin d → Bits l) :
      (Nat.card {a : Seed m D l // ∀ i, sample a (x i) = v i} : ℝ) /
        Nat.card (Seed m D l) = ((2:ℝ)^(l*d))⁻¹ := by
    have he (a : Seed m D l) : joint len a = v ↔ ∀ i, sample a (x i) = v i := by
      simp [funext_iff, joint]
    rw [seed_card,Flat.list_card (select (seeds m D l) (fun a => joint len a = v))
      _ (sel_nd (seed_nd ..) _) (fun a => sel_mem.trans
        ((and_iff_right (seed_mem a)).trans (he a)))]
    exact hf v
  refine ⟨?_,fibre y,fibre (fun _ => zeroBits l)⟩
  obtain ⟨v,hv⟩ := assign_get nd len y (zeroBits l)
  obtain ⟨a,ha⟩ := hi v
  refine ⟨a,fun i => (ha (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans ?_⟩
  simpa using hv i

namespace Private

/-- A conjunction of literals prescribing a bit at each listed coordinate. -/
def Holds (p : List (Fin n × Bool)) (x : Bits n) : Prop :=
  ∀ a ∈ p, x a.1 = a.2

theorem lit_iff (p : List (Fin n × Bool)) (x : Bits n) :
    lit (fun i (z : Bits n) => z i) p x = true ↔ Holds p x := by
  simp [lit, Holds, List.all_eq_true]

def points (X : Set (Bits n)) := select (allBits n) (fun x => x ∈ X)

theorem points_mem {X : Set (Bits n)} {x : Bits n} : x ∈ points X ↔ x ∈ X :=
  sel_mem.trans (and_iff_right (bit_mem x))

theorem points_nd (X : Set (Bits n)) : (points X).Nodup :=
  sel_nd (bit_nd _) _

theorem points_card (X : Set (Bits n)) : Nat.card X = (points X).length :=
  Flat.list_card _ (fun x => x ∈ X) (points_nd X) (fun _ => points_mem)

theorem filter_card (X : Set (Bits n)) (P : X → Prop) (Q : Bits n → Prop)
    (h : ∀ x : X, P x ↔ Q x) :
    Nat.card {x : X // P x} = (select (points X) Q).length := by
  refine (Nat.card_congr ((Equiv.subtypeEquivRight h).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ X) Q))).trans ?_
  exact Flat.list_card _ _ (sel_nd (points_nd X) Q) fun x =>
    sel_mem.trans (and_congr_left' points_mem)

variable {Y : Type*}

/-- Big(X, φ, e, x) in the notation of the paper. -/
def Big (X : Set (Bits n)) (φ : X → Y) (e : ℕ) (x : X) : Prop :=
  2^e < Nat.card {z : X // φ z = φ x}

/-- Encode the class of a point by its fibre in X, and points outside by the empty set. -/
def tag (X : Set (Bits n)) (φ : X → Y) (x : Bits n) : Set X :=
  {z | ∃ h : x ∈ X, φ z = φ ⟨x,h⟩}

theorem tag_eq {X : Set (Bits n)} (φ : X → Y) (x z : X) :
    tag X φ x = tag X φ z ↔ φ x = φ z := by
  constructor
  · intro h
    have hx : x ∈ tag X φ z := h ▸ (show x ∈ tag X φ x from ⟨x.prop,rfl⟩)
    exact hx.choose_spec
  · intro h
    ext w
    exact ⟨fun ⟨_,hw⟩ => ⟨z.prop,hw.trans h⟩,fun ⟨_,hw⟩ => ⟨x.prop,hw.trans h.symm⟩⟩

theorem big_iff {X : Set (Bits n)} (φ : X → Y) (e : ℕ) (x : X) :
    Big X φ e x ↔ Phase6B.Frequency.Big (points X) (tag X φ) e x := by
  unfold Big Phase6B.Frequency.Big Phase6B.Frequency.bucket
  rw [filter_card X _ (fun z => tag X φ z = tag X φ x) (fun z => (tag_eq φ z x).symm)]

end Private

open Private

/-- Lemma 8 on an indexed family of subsets of the cube. The certificate
condition already forces disjointness. Empty classes are harmless. -/
theorem lemma8_sets (C : Fin s → Set (Bits n)) (q e k : ℕ)
    (hs : ∀ i, Nat.card (C i) ≤ 2^e)
    (hc : ∀ i, ∃ p : List (Fin n × Bool), p.length ≤ q ∧
      (∀ x ∈ C i, Holds p x) ∧ (∀ j, j < i → ∀ x ∈ C j, ¬ Holds p x)) :
    let total := ∑ i, Nat.card (C i)
    2 * (k+1) * (total - ∑ j ∈ Finset.range (k+1), n.choose j) ≤ (2*q+e)*total := by
  choose p hp ho he using hc
  let row := fun i => (points (C i), p i)
  have ok : ∀ c ∈ List.ofFn row, BlockOK (fun i (x : Bits n) => x i) q e c := by
    intro c h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    refine ⟨points_nd _,fun x _ y _ h => funext h,hp i,?_,?_⟩
    · exact (points_card (C i)).symm.le.trans (hs i)
    · exact fun x h => (lit_iff _ _).mpr (ho i x (points_mem.mp h))
  have h := lemma8 q e k (List.ofFn row) ok (List.pairwise_ofFn.mpr (by
    intro i j hij x hx
    exact Bool.eq_false_iff.mpr fun h => he j i hij x (points_mem.mp hx) ((lit_iff _ _).mp h)))
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,row,points_card] using h

/-- Corollary 9 on an arbitrary domain. Only realized values need
certificates. No assumptions on Y are imposed. -/
theorem corollary9_set {Y : Type*} (X : Set (Bits n)) (φ : X → Y) (q e k s : ℕ)
    (hc : ∀ y ∈ Set.range φ, ∃ p : List (Fin n × Bool), p.length ≤ q ∧
      ∀ x : X, Holds p x ↔ φ x = y)
    (h : 2*(k+1)*(∑ i ∈ Finset.range (k+1), n.choose i)+(2*q+e)*s < 2*(k+1)*s) :
    Nat.card {x : X // ¬Big X φ e x} < s := by
  have hw (t : Set X) : ∃ p : List (Fin n × Bool),
      t ∈ Phase6B.Frequency.images (points X) (tag X φ) →
        p.length ≤ q ∧ ∀ x ∈ points X, lit (fun i (z : Bits n) => z i) p x = true ↔
          tag X φ x = t := by
    by_cases ht : t ∈ Phase6B.Frequency.images (points X) (tag X φ)
    · obtain ⟨z,hz,rfl⟩ := Phase6B.Frequency.images_mem.mp ht
      let w : X := ⟨z,points_mem.mp hz⟩
      obtain ⟨p,hp,hs⟩ := hc (φ w) ⟨w,rfl⟩
      refine ⟨p,fun _ => ⟨hp,fun x hx => ?_⟩⟩
      let v : X := ⟨x,points_mem.mp hx⟩
      exact (lit_iff _ _).trans ((hs v).trans (tag_eq φ v w).symm)
    · exact ⟨[],fun h => (ht h).elim⟩
  choose cert hcert using hw
  rw [filter_card X _ (fun z => ¬Phase6B.Frequency.Big (points X) (tag X φ) e z)
    (fun x => not_congr (big_iff φ e x))]
  exact corollary9 (points X) (points_nd X) (tag X φ) q e k s ⟨cert,hcert⟩ h

#print axioms lemma6_indexed
#print axioms lemma8_sets
#print axioms corollary9_set

end
end FirstBatch.I
