import FirstBatch.III.Path
import FirstBatch.III.Cube
import FirstBatch.III.Deletion

/-! # Two blocks of difference coordinates

The lengths of the blocks are `a+1` and `n+1`. The first coordinates in each
block carry parity. We keep the permutation of the actual difference positions
explicit, so the same proof covers the original and recoded observations. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d a n : ℕ}

abbrev Seed (a n : ℕ) := Word a × Word n

structure Layout (d a n : ℕ) where
  index : (Fin (a+1) ⊕ Fin (n+1)) ≃ Fin (d+1)
  ordered : a ≤ n

namespace Layout

variable (L : Layout d a n)
include L

theorem size : d = a + n + 1 := by
  have he := Fintype.card_congr L.index
  simp only [Fintype.card_sum, Fintype.card_fin] at he
  omega

theorem positive : 0 < d := by rw [L.size]; omega

theorem seed_card : Fintype.card (Seed a n) = N d := by
  rw [Fintype.card_prod, card_word, card_word, ← pow_add, L.size, N_succ]

def left (b : Word (d+1)) : Word (a+1) := fun i => b (L.index (.inl i))
def right (b : Word (d+1)) : Word (n+1) := fun j => b (L.index (.inr j))
def join (u : Word (a+1)) (v : Word (n+1)) : Word (d+1) :=
  fun i => Sum.elim u v (L.index.symm i)

@[simp] theorem left_join (u : Word (a+1)) (v : Word (n+1)) :
    L.left (L.join u v) = u := by funext i; simp [left, join]

@[simp] theorem right_join (u : Word (a+1)) (v : Word (n+1)) :
    L.right (L.join u v) = v := by funext i; simp [right, join]

@[simp] theorem join_left_right (b : Word (d+1)) : L.join (L.left b) (L.right b) = b := by
  funext i
  obtain ⟨j,rfl⟩ := L.index.surjective i
  cases j <;> simp [join, left, right]

theorem parity_split (b : Word (d+1)) : parity (L.left b) + parity (L.right b) = parity b := by
  have h := Equiv.sum_comp L.index b
  rw [Fintype.sum_sum_type] at h
  exact h

@[simp] theorem parity_join (u : Word (a+1)) (v : Word (n+1)) :
    parity (L.join u v) = parity u + parity v := by
  simpa only [left_join, right_join] using (L.parity_split (L.join u v)).symm

theorem dist_split (b b' : Word (d+1)) :
    hammingDist b b' =
      hammingDist (L.left b) (L.left b') + hammingDist (L.right b) (L.right b') := by
  have h := Equiv.sum_comp L.index (fun i => if b i = b' i then (0:ℕ) else 1)
  rw [Fintype.sum_sum_type] at h
  simp only [dist_sum]
  exact h.symm

def U (b : Bit) (x : Word d) := L.left (D b x)
def V (b : Bit) (x : Word d) := L.right (D b x)
def color (y : Word d) := parity (L.U 1 y)
def decode (u : Word (a+1)) (v : Word (n+1)) := assemble (L.join u v)

theorem parity_path (b : Bit) (x : Word d) :
    parity (L.U b x) + parity (L.V b x) = b :=
  (L.parity_split (D b x)).trans (parity_D b x)

theorem parity_V (y : Word d) : parity (L.V 1 y) = 1 + L.color y := by
  have he := L.parity_path 1 y
  unfold color
  calc
    _ = (parity (L.U 1 y) + parity (L.V 1 y)) + parity (L.U 1 y) := by
      rw [add_comm (parity (L.U 1 y)), bit_twice]
    _ = _ := by rw [he]

theorem D_decode {b : Bit} {u : Word (a+1)} {v : Word (n+1)}
    (h : parity u + parity v = b) : D b (L.decode u v) = L.join u v := by
  simpa only [parity_join, h, decode] using D_assemble (L.join u v)

theorem U_decode {b : Bit} {u : Word (a+1)} {v : Word (n+1)}
    (h : parity u + parity v = b) : L.U b (L.decode u v) = u := by
  rw [U, L.D_decode h, left_join]

theorem V_decode {b : Bit} {u : Word (a+1)} {v : Word (n+1)}
    (h : parity u + parity v = b) : L.V b (L.decode u v) = v := by
  rw [V, L.D_decode h, right_join]

theorem path_ext {b : Bit} {x y : Word d} (hu : L.U b x = L.U b y) (hv : L.V b x = L.V b y) :
    x = y := by
  apply D_injective b
  rw [← L.join_left_right (D b x), ← L.join_left_right (D b y)]
  exact congrArg₂ L.join hu hv

theorem distance (x y : Word d) :
    hammingDist (L.U 0 x) (L.U 1 y) + hammingDist (L.V 0 x) (L.V 1 y) =
      1 + 2 * r x y := (L.dist_split _ _).symm.trans (distance_D x y)

end Layout

/-- A family of translations on the shorter block indexed by the longer one.
The parity condition makes every resulting difference string odd. -/
structure Translation (a n : ℕ) where
  val : Word (n+1) → Word (a+1)
  par : ∀ v, parity (val v) = 1 + parity v

namespace Translation

/-- The product coordinates in construction (10). -/
def raw (a n : ℕ) : Translation a n where
  val v := (1 + parity v) • unit 0
  par v := by rcases bit_cases (parity v) with h | h <;> simp [h]

/-- Extend the map of standard basis vectors in (9). -/
def H (h : Fin (n+1) → Fin (a+1)) := labels fun j => unit (h j)

theorem H_flip (h : Fin (n+1) → Fin (a+1)) (v : Word (n+1)) (i : Fin (n+1)) :
    H h (flip v i) = flip (H h v) (h i) := labels_flip ..

theorem parity_H (h : Fin (n+1) → Fin (a+1)) (v : Word (n+1)) :
    parity (H h v) = parity v := by
  refine word_induction (fun u => parity (H h u) = parity u) ?_ ?_ v
  · simp [H, labels]
  · intro u i hu
    rw [H_flip, parity_flip, parity_flip, hu]

def slice (h : Fin (n+1) → Fin (a+1)) : Translation a n where
  val v := unit 0 + H h v
  par v := by rw [parity_add, parity_unit, parity_H]

theorem slice_flip (h : Fin (n+1) → Fin (a+1)) (v : Word (n+1)) (i : Fin (n+1)) :
    (slice h).val (flip v i) = flip ((slice h).val v) (h i) := by
  change unit 0 + H h (flip v i) = _
  rw [H_flip]
  exact (add_assoc _ _ _).symm

end Translation

namespace Layout
variable (L : Layout d a n) (J : Translation a n)

/-- Grid of paths of the indicated color. -/
def grid (b : Bit) (z : Seed a n) : Word d :=
  let v := extend (1+b) z.2
  L.decode (extend 0 z.1 + J.val v) v

private theorem grid_par (b : Bit) (z : Seed a n) :
    parity (extend 0 z.1 + J.val (extend (1+b) z.2)) + parity (extend (1+b) z.2) = 1 := by
  rw [parity_add, parity_extend, zero_add, J.par, bit_twice]

theorem U_grid (b : Bit) (z : Seed a n) :
    L.U 1 (L.grid J b z) = extend 0 z.1 + J.val (extend (1+b) z.2) :=
  L.U_decode (grid_par J b z)

theorem V_grid (b : Bit) (z : Seed a n) :
    L.V 1 (L.grid J b z) = extend (1+b) z.2 :=
  L.V_decode (grid_par J b z)

@[simp] theorem color_grid (b : Bit) (z : Seed a n) : L.color (L.grid J b z) = b := by
  rw [color, U_grid, parity_add, parity_extend, zero_add, J.par, parity_extend, bit_twice']

theorem grid_injective (b : Bit) : Function.Injective (L.grid J b) := by
  intro z z' he
  have hv := congrArg (L.V 1) he
  rw [V_grid, V_grid] at hv
  have he₂ := extend_injective _ hv
  have hu := congrArg (L.U 1) he
  rw [U_grid, U_grid, he₂] at hu
  exact Prod.ext (extend_injective _ (add_right_cancel hu)) he₂

theorem grid_surjective (b : Bit) (y : Word d) (hy : L.color y = b) :
    ∃ z, L.grid J b z = y := by
  have hv : parity (L.V 1 y) = 1+b := (L.parity_V y).trans (by rw [hy])
  have hu : parity (L.U 1 y + J.val (L.V 1 y)) = 0 := by
    rw [parity_add, J.par, L.parity_V, bit_twice']
    exact bit_double _
  refine ⟨(rest (L.U 1 y + J.val (L.V 1 y)), rest (L.V 1 y)), L.path_ext (b := 1) ?_ ?_⟩
  · simp only [U_grid, extend_rest _ hv, extend_rest _ hu, word_twice]
  · exact (L.V_grid ..).trans (extend_rest _ hv)

def side (b : Bit) : Law (Word d) := (Law.uniform (Seed a n)).map (L.grid (Translation.raw a n) b)

theorem map_grid_apply (b : Bit) (y : Word d) :
    (Law.uniform (Seed a n)).map (L.grid J b) y =
      if L.color y = b then (N d : ℝ)⁻¹ else 0 := by
  simpa only [L.seed_card] using uniform_fiber (L.grid J b) (fun y => L.color y = b)
    (L.grid_injective J b) (L.color_grid J b) (L.grid_surjective J b) y

theorem side_apply (b : Bit) (y : Word d) :
    L.side b y = if L.color y = b then (N d : ℝ)⁻¹ else 0 :=
  L.map_grid_apply _ b y

theorem map_grid (b : Bit) :
    (Law.uniform (Seed a n)).map (L.grid J b) = L.side b := by
  ext y
  rw [L.map_grid_apply, L.side_apply]

theorem side_disjoint (y : Word d) : L.side 0 y = 0 ∨ L.side 1 y = 0 := by
  rcases bit_cases (L.color y) with h | h <;> simp [L.side_apply, h]

theorem U_raw_zero (z : Seed a n) :
    L.U 1 (L.grid (Translation.raw a n) 0 z) = extend 0 z.1 := by
  simp [U_grid, Translation.raw]

theorem U_raw_one (z : Seed a n) :
    L.U 1 (L.grid (Translation.raw a n) 1 z) = flip (extend 0 z.1) 0 := by
  simp only [U_grid, Translation.raw, parity_extend, bit_double, add_zero, one_smul, flip]

include L in
/-- Every long coordinate controls one short coordinate, with none missed. -/
theorem has_surjection : ∃ h : Fin (n+1) → Fin (a+1), Function.Surjective h := by
  have hn := L.ordered
  refine ⟨fun j => ⟨min j.val a, by omega⟩, fun i => ⟨⟨i.val, by omega⟩, ?_⟩⟩
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

end Layout
end FirstBatch.III
