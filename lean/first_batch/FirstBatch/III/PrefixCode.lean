import FirstBatch.III.Cube
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Section 4.4. The Hamming code on the initial coordinates

The enumeration of nonzero k-bit words can be arbitrary. Its domain
is exactly the first 2^k - 1 positions. Every subsequent column of the
parity-check map is zero. -/

noncomputable section
open Finset

namespace FirstBatch.III.Hamming
variable {n k : ℕ}

def width (k : ℕ) := 2^k - 1

/-- The largest perfect length at most n, including n = 0. -/
theorem largest (n : ℕ) :
    width (Nat.log 2 (n+1)) ≤ n ∧
      ∀ j, width j ≤ n → width j ≤ width (Nat.log 2 (n+1)) := by
  unfold width
  have h : 2^(Nat.log 2 (n+1)) ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  refine ⟨by omega,fun j hj => ?_⟩
  have le := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
    (by omega : 2^j ≤ n+1)
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) 1

def enumerate (k : ℕ) : Fin (width k) ≃ {v : Word k // v ≠ 0} :=
  Fintype.equivOfCardEq (by
    have e := Fintype.card_subtype_compl (fun v : Word k => v = 0)
    rw [Fintype.card_subtype_eq,card_word] at e
    rw [Fintype.card_fin]
    exact e.symm)

def label (n k : ℕ) (i : Fin n) : Word k :=
  if hi : i.val < width k then (enumerate k ⟨i.val,hi⟩).val else 0

theorem initial (h : width k ≤ n) (i : Fin (width k)) :
    label n k (i.castLE h) = (enumerate k i).val := by
  simp [label,i.isLt]

theorem tail (i : Fin n) (h : width k ≤ i.val) : label n k i = 0 :=
  dif_neg (not_lt.mpr h)

theorem support (i : Fin n) : label n k i ≠ 0 ↔ i.val < width k := by
  by_cases hi : i.val < width k
  · rw [label,dif_pos hi]
    exact ⟨fun _ => hi,fun _ => (enumerate k _).property⟩
  · rw [tail i (not_lt.mp hi)]
    simp [hi]

theorem distinct {i j : Fin n} (hi : i.val < width k) (hj : j.val < width k)
    (e : label n k i = label n k j) : i = j := by
  rw [label,label,dif_pos hi,dif_pos hj] at e
  have eq := (enumerate k).injective
    (show enumerate k ⟨i.val,hi⟩ = enumerate k ⟨j.val,hj⟩ from Subtype.ext e)
  exact Fin.ext (congrArg (@Fin.val (width k)) eq)

theorem once (h : width k ≤ n) (v : Word k) (hv : v ≠ 0) :
    ∃! i : Fin n, label n k i = v := by
  let j := (enumerate k).symm ⟨v,hv⟩
  have e : label n k (j.castLE h) = v := by simp [initial h,j]
  refine ⟨j.castLE h,e,fun i hi => ?_⟩
  exact distinct ((support i).mp (hi.symm ▸ hv)) j.isLt (hi.trans e.symm)

/-- The syndrome is the linear extension of those columns. -/
def check (n k : ℕ) : Word n →ₗ[Bit] Word k where
  toFun := labels (label n k)
  map_add' := labels_add _
  map_smul' b x := by rcases bit_cases b with rfl | rfl <;> simp [labels]

@[simp] theorem column (i : Fin n) : check n k (unit i) = label n k i :=
  labels_unit _ _

theorem ones (x : Word n) : check n k x =
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < width k ∧ x i = 1), label n k i := by
  rw [sum_filter]
  change ∑ i, x i • label n k i = _
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < width k
  · rcases bit_cases (x i) with h | h <;> simp [hi,h]
  · simp [tail i (not_lt.mp hi)]

theorem onto (h : width k ≤ n) : Function.Surjective (check n k) := by
  intro v
  by_cases hv : v = 0
  · exact ⟨0,by simp [hv]⟩
  obtain ⟨i,e,_⟩ := once h v hv
  exact ⟨unit i,(column i).trans e⟩

theorem kernel_size (h : width k ≤ n) :
    Nat.card (LinearMap.ker (check n k)) = 2^(n-k) := by
  have e := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (check n k))
  have iso := LinearMap.quotKerEquivOfSurjective (check n k) (onto h)
  rw [Nat.card_congr iso.toEquiv,Nat.card_eq_fintype_card (α:=Word n),
    Nat.card_eq_fintype_card (α:=Word k),card_word,card_word] at e
  have hk : k ≤ n := by
    have b := Nat.lt_two_pow_self (n:=k)
    unfold width at h
    omega
  apply Nat.mul_right_cancel (Nat.two_pow_pos k)
  rw [← e,← pow_add,Nat.sub_add_cancel hk]

def centers (n k : ℕ) := univ.filter fun x : Word n => check n k x = 0

@[simp] theorem mem_centers (x : Word n) : x ∈ centers n k ↔ check n k x = 0 := by
  simp [centers]

theorem centers_size (h : width k ≤ n) : (centers n k).card = 2^(n-k) := by
  let e : centers n k ≃ LinearMap.ker (check n k) :=
    Equiv.subtypeEquivRight (fun x => (mem_centers x).trans LinearMap.mem_ker.symm)
  rw [← kernel_size h,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem cancel (h : width k ≤ n) {x : Word n} (hx : check n k x ≠ 0) :
    ∃ i : Fin n, i.val < width k ∧ label n k i = check n k x ∧
      flip x i ∈ centers n k := by
  obtain ⟨i,e,_⟩ := once h (check n k x) hx
  refine ⟨i,(support i).mp (e.symm ▸ hx),e,?_⟩
  rw [mem_centers,flip,map_add,column,e,word_double]

theorem dominates (h : width k ≤ n) : Dominates (centers n k) := by
  intro x
  by_cases hx : check n k x = 0
  · exact ⟨x,(mem_centers x).mpr hx,Near.refl x⟩
  obtain ⟨i,_,_,c⟩ := cancel h hx
  exact ⟨flip x i,c,Or.inr ⟨i,rfl⟩⟩

/-- The prescribed maximal prefix, the zero tail and the resulting
dominating kernel all refer to the same surjective linear map. -/
theorem prefix_code (n : ℕ) :
    let k := Nat.log 2 (n+1)
    let m := width k
    m ≤ n ∧ (∀ j, width j ≤ n → width j ≤ m) ∧
    (∀ i : Fin n, check n k (unit i) ≠ 0 ↔ i.val < m) ∧
    (∀ v : Word k, v ≠ 0 → ∃! i : Fin n, check n k (unit i) = v) ∧
    Function.Surjective (check n k) ∧ Nat.card (LinearMap.ker (check n k)) = 2^(n-k) ∧
    (centers n k).card = 2^(n-k) ∧ Dominates (centers n k) ∧ gamma n ≤ 2^(n-k) := by
  obtain ⟨a,b⟩ := largest n
  refine ⟨a,b,?_,?_,onto a,kernel_size a,centers_size a,dominates a,
    (gamma_le (dominates a)).trans_eq (centers_size a)⟩
  · intro i
    rw [column]
    exact support i
  · intro v hv
    simp only [column]
    exact once a v hv

#print axioms prefix_code
end FirstBatch.III.Hamming
