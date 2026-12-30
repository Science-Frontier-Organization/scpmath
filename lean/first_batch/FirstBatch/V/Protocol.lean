import FirstBatch.V.Purchase

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped Classical
/-- A record of k purchased units. The cap bounds actual expenditure. -/
def inCap (D : Cap) (k : ℕ) := k ≤ D.getD k
def seeds (w v : Path) := ∀ i, (v i).2 = (w i).2
def matchAt (w v : Path) (i n : ℕ) := record (v i).1 n = record (w i).1 n

theorem billed_zero (t : ℕ) : billed t 0 = 0 := by
  unfold billed hit
  split_ifs <;> omega

theorem rebill (t k : ℕ) : billed t (billed t k) = billed t k := by
  unfold billed hit
  split_ifs <;> omega

theorem record_billed (x : Case) (k : ℕ) : record x (billed x.1 k) = record x k := by
  simp only [record,rebill]
  unfold billed hit
  split_ifs <;> first | rfl | omega

theorem record_match {x y : Case} {k : ℕ} (e : record x k = record y k) :
    hit x.1 k ↔ hit y.1 k := by
  have g := congrArg Prod.snd e
  simp only [record] at g
  split_ifs at g with h u u
  · exact iff_of_true h u
  · exact iff_of_false h u

theorem record_le (x y : Case) {n k : ℕ} (hn : n ≤ k)
    (h : record x k = record y k) : record x n = record y n := by
  have e : billed x.1 k = billed y.1 k := congrArg Prod.fst h
  have a := record_match h
  by_cases q : hit x.1 k
  · have g := a.mp q
    have b := congrArg Prod.snd h
    simp only [record,if_pos q,if_pos g,Option.some.injEq] at b
    rw [billed,billed,if_pos q,if_pos g] at e
    exact congrArg (fun z => record z n) (Prod.ext e b)
  · have g := mt a.mpr q
    have u : ¬hit x.1 n := fun z => q ⟨z.1,z.2.trans hn⟩
    have v : ¬hit y.1 n := fun z => g ⟨z.1,z.2.trans hn⟩
    simp [record,billed,u,v]

theorem record_extended {x y : Case} {k : ℕ}
    (h : record x (billed y.1 k) = record y (billed y.1 k)) :
    record x k = record y k := by
  by_cases v : hit y.1 k
  · have a : hit y.1 (billed y.1 k) := by rw [billed,if_pos v]; exact ⟨v.1,le_rfl⟩
    have b := (record_match h).mpr a
    have e := congrArg Prod.fst h
    have u := congrArg Prod.snd h
    change billed x.1 (billed y.1 k) = billed y.1 (billed y.1 k) at e
    rw [show billed x.1 (billed y.1 k) = x.1 from if_pos b,
      show billed y.1 (billed y.1 k) = y.1 from if_pos a] at e
    simp only [record,if_pos a,if_pos b] at u
    have g : x = y := Prod.ext e (Option.some.inj u)
    rw [g]
  · rwa [billed,if_neg v] at h

/-- Transcript stability of an allocation. Interleaving, revisiting and
randomization are allowed. A rule that pays for the same case twice still
has at most one distinct reveal there. -/
structure Allocation (D : Cap) (B : ℝ) (f : Path → ℝ) where
  effort : Path → ℕ → ℕ
  meas : ∀ i, Measurable fun w => effort w i
  output : Measurable f
  cap : ∀ w i, inCap D (effort w i)
  budget : ∀ w (s : Finset ℕ), (∑ i ∈ s, (effort w i : ℝ)) ≤ B
  stable : ∀ w v, seeds w v → (∀ i, matchAt w v i (effort w i)) →
    effort v = effort w ∧ f v = f w

variable {D : Cap} {B : ℝ} {f : Path → ℝ}

namespace Allocation
variable (p : Allocation D B f)

def bought (w : Path) := {i | hit (time w i) (p.effort w i)}
theorem bought_meas (i : ℕ) : MeasurableSet {w | i ∈ p.bought w} := by
  have a : Measurable fun w : Path => time w i := (measurable_pi_apply i).fst.fst
  exact (measurableSet_lt measurable_const a).inter (measurableSet_le a (p.meas i))

def oracle : Purchase D f where
  measurable := p.output
  seen := p.bought
  inspect := p.bought_meas
  legal w i hi := by
    have q : hit (time w i) (p.effort w i) := hi
    have c := p.cap w i
    cases D with
    | none => exact ⟨q.1,le_rfl⟩
    | some d => exact ⟨q.1,q.2.trans c⟩
  stable w v h e := by
    have b : ∀ i, matchAt w v i (p.effort w i) := by
      intro i
      by_cases g : i ∈ p.bought w
      · unfold matchAt
        rw [e i g]
      · have a : ¬hit (w i).1.1 (p.effort w i) := g
        simp [matchAt,record,billed,(h i).1,a]
    obtain ⟨u,r⟩ := p.stable w v (fun i => (h i).2) b
    refine ⟨?_,r⟩
    ext i
    simp only [bought,Set.mem_setOf_eq,time,u,(h i).1]

theorem fee (w : Path) {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ p.bought w) :
    (s.card : ℝ) ≤ (∑ i ∈ s, (time w i:ℝ)) ∧ (∑ i ∈ s, (time w i:ℝ)) ≤ B := by
  have q (i) (hi : i ∈ s) : hit (time w i) (p.effort w i) := hs hi
  constructor
  · have v : (∑ _ ∈ s, (1:ℝ)) ≤ ∑ i ∈ s, (time w i:ℝ) :=
      sum_le_sum fun i hi => by exact_mod_cast (show 1 ≤ time w i from (q i hi).1)
    simpa using v
  · exact (sum_le_sum (fun i hi => Nat.cast_le.mpr (q i hi).2)).trans (p.budget w s)

theorem finite (w : Path) : (p.bought w).Finite := by
  by_contra h
  obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq h (⌊B⌋₊+1)
  have q := p.fee w hs
  have v := q.1.trans q.2
  rw [e,Nat.cast_add,Nat.cast_one] at v
  exact (Nat.lt_floor_add_one B).not_le v

theorem bounded : p.oracle.Bounded B := by
  intro w
  refine ⟨p.finite w,fun n => ?_⟩
  exact (p.fee w (s:=(range n).filter (fun i => i ∈ p.bought w))
    (fun _ hi => (mem_filter.mp hi).2)).2

end Allocation

end
end FirstBatch.V
