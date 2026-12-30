import Coverage

/-!
Paper I, §5. An alternative finite bound for Corollary 17.

First fix only the non-data inputs. Use one extra validation state for each
cached coordinate on the projected graph. This keeps the block length at m,
so there is no padding loss and no union over rereads of auxiliary inputs.
-/
namespace FirstBatch.I
open Classical Phase6B Phase6B.Explicit Phase6B.Boolean Phase6B.Segments Phase6B.Frequency
open Phase6B.Shift Phase6B.Seeds Phase6B.Semantic Phase6B.Eight Phase6B.Windows
open Phase6B.Ports Phase6B.Triangle Phase6B.Volume Phase7B
noncomputable section

variable {m d l p u k : Nat} {Q : Type}

/-- Count just the distinct source coordinates appearing at least twice. -/
def DataBudget (G : Graph (Port m d l p) Q) (k : Nat) (w : Instance m d l p) : Prop :=
  ∃ t, Reads G w G.start t G.finish ∧ cost (t.filterMap plain) ≤ k

theorem data_zero (G : Graph (Port m d l p) Q) (w : Instance m d l p) :
    DataBudget G 0 w ↔ OnceData G w := by
  simp only [DataBudget,OnceData,Nat.le_zero,zero_cost]

theorem project_budget {G : Graph (Port m d l p) Q} {w : Instance m d l p}
    (h : DataBudget G k w) :
    Cheap (restrict G (coeffs w) (padding w) (sealBit w)) k (data w) := by
  obtain ⟨t, ht, hc⟩ := h
  refine ⟨t.filterMap plain, project ?_, hc⟩
  rw [reconstruct]
  exact ht

private theorem good_cover (hu : 2 ≤ u)
    (a : Seed (width u) degreeN (4*u)) (c : Bool)
    (ok : a ∉ badSeeds (width u) side (4*u)) :
    Covers (slice a c) (allBits (width u)) (2^(4*u+1)) (2^(36*u-11)) := by
  intro Q G rel qs pool size
  have ub := explicit_slice (b:=64*u) (by omega) (rate_side hu) rfl a c ok G rel qs pool
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ub
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 7))))
  rw [bit_len, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width block; omega)

private theorem data_slice {loss : Nat} (hl : loss ≤ 15*u) (hu : 2 ≤ u)
    (a : Seed (width u) degreeN (4*u)) (c : Bool)
    (ok : a ∉ badSeeds (width u) side (4*u))
    (G : Graph (Fin (width u)) Q) (rel : Reliable G (slice a c))
    (qs : List Q) (pool : ∀ q, q ∈ qs)
    (size : qs.length ≤ 2^(4*u)) (hk : k ≤ 8*u)
    (weight : volume (width u) k * 2^k ≤ 2^loss) :
    (select (allBits (width u)) (Cheap G k)).length ≤ 2^(width u-(36*u-loss-11)) := by
  have le : qs.length + k ≤ 2^(4*u+1) := by
    have b : 8*u ≤ 2^(4*u) := by
      have t : 4*u-1 < 2^(4*u-1) := Nat.lt_two_pow_self
      have e : 2^(4*u) = 2^(4*u-1) * 2 := by
        rw [← Nat.pow_succ, show (4*u-1).succ = 4*u by omega]
      omega
    rw [Nat.pow_succ]
    omega
  have t := transfer (bit_nd _) (good_cover hu a c ok) (List.finRange _) coord_mem k G rel qs pool le
  rw [List.length_finRange,bit_len] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (36*u-11))
  apply Nat.le_trans t
  apply Nat.le_trans (Nat.mul_le_mul_right _ weight)
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem sum_budget {e cut s X A D P : Nat}
    (hc : 4*u+e+2 ≤ cut) (hc' : cut ≤ 64*u) (fit : 64*u ≤ m)
    (bad : D * 2^(64*u) ≤ A)
    (total : 2^(4*u)*P = A*2^s*2^m)
    (cnt : X ≤ D*(2^s*2)*2^m + A*(2^s*2)*2^(m-cut)) :
    2^e*X ≤ P := by
  let b := 4*u + e
  have discard : D * 2^(b+2) ≤ A :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by unfold b; omega))) bad
  have pay : 2^(m-cut)*2^(b+2) ≤ 2^m := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*u))
  rw [total, ← Nat.mul_assoc, ← Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos 1)
  calc
    _ ≤ 2^b * (D*(2^s*2)*2^m + A*(2^s*2)*2^(m-cut)) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt)
    _ = D*2^(b+2)*(2^s*2^m) + A*2^s*(2^(m-cut)*2^(b+2)) := by
      rw [Nat.mul_add,Nat.add_mul,Nat.pow_add 2 b,Nat.pow_two]
      ac_rfl
    _ ≤ A*(2^s*2^m) + A*2^s*2^m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ discard) (Nat.mul_le_mul_left _ pay)
    _ = _ := by rw [Nat.mul_assoc A, Nat.mul_two]

/-- Split by rows, padding and check bit. The same conditioning
step can be used for a cache or for a restriction of the graph. -/
theorem aggregate {e cut : Nat}
    (hc : 4*u+e+2 ≤ cut) (hc' : cut ≤ 64*u)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (good : ∀ (a : Seed (width u) degreeN (4*u)) (c : Bool),
      a ∉ badSeeds (width u) side (4*u) →
        ∀ B : Graph (Fin (width u)) Q, Reliable B (slice a c) →
          (select (allBits (width u)) (Cheap B k)).length ≤ 2^(width u-cut)) :
    2^e * (select (domain u p) (DataBudget G k)).length ≤ (domain u p).length := by
  apply sum_budget hc hc' (m:=width u) (by unfold width block; omega)
    (union_bound (rate_count u)) (positive_count (d:=degreeN) (by decide) (width u) _ p)
  let X := select (domain u p) (DataBudget G k)
  have nd : X.Nodup := sel_nd (positive_nd ..) _
  let bad := fun w : Instance (width u) degreeN (4*u) p =>
    coeffs w ∈ badSeeds (width u) side (4*u)
  rw [← split_len X bad]
  apply Nat.add_le_add
  · apply class_len _ (sel_nd nd _) _ (fun _ h => (sel_mem.mp h).2)
    intro z _
    exact ⟨allBits _, Nat.le_of_eq (bit_len _), fun _ _ _ => bit_mem _⟩
  · apply class_len _ (sel_nd nd _) _ (fun _ _ => seed_mem _)
    intro z _
    by_cases exception : z.1 ∈ badSeeds (width u) side (4*u)
    · refine ⟨[],Nat.zero_le _,?_⟩
      intro w hw hz
      rw [←hz] at exception
      exact False.elim ((sel_mem.mp hw).2 exception)
    · let B := restrict G z.1 z.2.1 z.2.2
      refine ⟨select (allBits _) (Cheap B k), good _ _ exception B
        (restrict_sound rel _ _ _), ?_⟩
      intro w hw hz
      apply sel_mem.mpr
      refine ⟨bit_mem _,?_⟩
      unfold B
      rw [←hz]
      exact project_budget (sel_mem.mp (sel_mem.mp hw).1).2

theorem count_general {loss : Nat} (hl : loss ≤ 15*u) (hu : 2 ≤ u)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) (size : qs.length ≤ 2^(4*u))
    (hk : k ≤ 8*u) (weight : volume (width u) k * 2^k ≤ 2^loss) :
    2^(32*u-loss-13) * (select (domain u p) (DataBudget G k)).length ≤ (domain u p).length := by
  exact aggregate (cut:=36*u-loss-11) (by omega) (by omega) G rel
    (fun a c ok B re => data_slice hl hu a c ok B re qs pool size hk weight)

theorem finite_rereads (hu : 2 ≤ u)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) (size : qs.length ≤ 2^(4*u))
    (hk : k ≤ 8*u) (weight : volume (width u) k * 2^k ≤ 2^(8*u)) :
    2^(24*u-13) * (select (domain u p) (DataBudget G k)).length ≤ (domain u p).length := by
  rw [show 24*u-13 = 32*u-8*u-13 by omega]
  exact count_general (loss:=8*u) (by omega) hu G rel qs pool size hk weight

theorem reread_lower (hu : 2 ≤ u) (hp : p < step)
    (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs)
    (hk : k ≤ 8*u) (weight : volume (width u) k * 2^k ≤ 2^(8*u))
    (each : ∀ w, target w → DataBudget G k w) :
    2^(lengthN u p / step) < qs.length := by
  have rate : lengthN u p / step ≤ 4*u := by
    rw [progression]
    have h : step*u + 1+p < (u+2)*step := by
      rw [Nat.add_mul, Nat.mul_comm u]
      omega
    have := (Nat.div_lt_iff_lt_mul step_pos).mpr h
    omega
  apply Nat.lt_of_not_ge
  intro sm
  have bound := finite_rereads hu G rel qs pool
    (Nat.le_trans sm (Nat.pow_le_pow_right (by decide) rate)) hk weight
  have sub : (domain u p).length ≤ (select (domain u p) (DataBudget G k)).length :=
    list_bound (positive_nd ..) (fun w hw => sel_mem.mpr ⟨hw,each w ((positive_iff w).mp hw)⟩)
  have a := Nat.le_trans (Nat.mul_le_mul (show 2^1 ≤ 2^(24*u-13) from
    Nat.pow_le_pow_right (by decide) (by omega)) sub) bound
  have := inhabited u p
  omega

#print axioms finite_rereads
#print axioms reread_lower
end
end FirstBatch.I
