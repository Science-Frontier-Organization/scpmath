import FirstBatch.IV.Clock
import FirstBatch.IV.Grid
import FirstBatch.IV.Projection
import Mathlib.Data.Nat.Find

/-! # Rounding the square-root clock onto a uniform mesh

The cell lengths are rounded upwards. This keeps all the intensity
corrections nonnegative. Padding at the right end puts the model on a
whole number of physical units and leaves every observation at an exact
fine-cell boundary.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section

variable {b n M i j N : ℕ}

def horizon (b n : ℕ) := ⌈clock b (n+1)⌉₊ + 1
def mesh (b n : ℕ) := (horizon b n)^3 + (n+1)^2 * horizon b n
def block (b M i : ℕ) := ⌈(M:ℝ) * width b i⌉₊
def rounded (b M i : ℕ) := (block b M i : ℝ) / M
def mark (b M i : ℕ) := ∑ j ∈ range i, block b M j
def code (b M j : ℕ) := Nat.findGreatest (fun i => mark b M i ≤ j) j

lemma horizon_pos (b n : ℕ) : 0 < horizon b n := Nat.succ_pos _
lemma horizon_ge (b n : ℕ) : clock b (n+1) + 1 ≤ horizon b n := by
  rw [horizon,Nat.cast_succ]
  exact add_le_add (Nat.le_ceil _) le_rfl

lemma horizon_le (b n : ℕ) : (horizon b n:ℝ) ≤ clock b (n+1)+2 := by
  rw [horizon,Nat.cast_succ]
  linarith [Nat.ceil_lt_add_one (clock_nonneg b (n+1))]

lemma mesh_cube (b n : ℕ) : horizon b n ^ 3 ≤ mesh b n := Nat.le_add_right _ _
lemma mesh_area (b n : ℕ) : (n+1)^2 * horizon b n ≤ mesh b n := Nat.le_add_left _ _

lemma mesh_length (b n : ℕ) : n+1 ≤ mesh b n := by
  have h : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  exact (h.trans (Nat.le_mul_of_pos_right _ (horizon_pos b n))).trans (mesh_area b n)

lemma mesh_pos (b n : ℕ) : 0 < mesh b n := (Nat.succ_pos _).trans_le (mesh_length b n)

lemma block_pos (hb : 0 < b) (hM : 0 < M) (i : ℕ) : 0 < block b M i :=
  Nat.ceil_pos.mpr (mul_pos (by positivity) (width_pos hb i))

lemma rounded_lower (b : ℕ) (hM : 0 < M) (i : ℕ) : width b i ≤ rounded b M i := by
  rw [rounded,le_div_iff₀ (by positivity),mul_comm]
  exact Nat.le_ceil _

lemma rounded_upper (b : ℕ) (hM : 0 < M) (i : ℕ) :
    rounded b M i ≤ width b i + 1/(M:ℝ) := by
  rw [rounded,div_le_iff₀ (by positivity),add_mul,one_div,inv_mul_cancel₀ (by positivity),mul_comm]
  exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (width_nonneg b i))).le

@[simp] lemma mark_zero (b M : ℕ) : mark b M 0 = 0 := by simp [mark]

lemma mark_succ (b M i : ℕ) : mark b M (i+1) = mark b M i + block b M i := by
  rw [mark,mark,sum_range_succ]

lemma mark_strict (hb : 0 < b) (hM : 0 < M) : StrictMono (mark b M) :=
  by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [mark_succ]
    exact Nat.lt_add_of_pos_right (block_pos hb hM i)

lemma mark_eq (b M i : ℕ) :
    (mark b M i:ℝ) / M = ∑ j ∈ range i, rounded b M j := by
  simp only [mark,rounded,Nat.cast_sum,sum_div]

lemma sum_width_range (b i : ℕ) : ∑ j ∈ range i, width b j = clock b i := by
  simpa [Nat.Ico_zero_eq_range] using sum_width b (Nat.zero_le i)

lemma mark_lower (b : ℕ) (hM : 0 < M) (i : ℕ) : clock b i ≤ (mark b M i:ℝ)/M := by
  rw [mark_eq,← sum_width_range b i]
  exact sum_le_sum fun j _ => rounded_lower b hM j

lemma mark_upper (b : ℕ) (hM : 0 < M) (i : ℕ) :
    (mark b M i:ℝ)/M ≤ clock b i + (i:ℝ)/M := by
  rw [mark_eq]
  refine (sum_le_sum fun j (_ : j ∈ range i) => rounded_upper b hM j).trans ?_
  rw [sum_add_distrib,sum_width_range,sum_const,nsmul_eq_mul,card_range,mul_one_div]

lemma mark_bound (b : ℕ) (hM : n+1 ≤ M) (hi : i ≤ n+1) :
    mark b M i ≤ horizon b n * M := by
  have hm : 0 < M := lt_of_lt_of_le (Nat.succ_pos n) hM
  have h : (i:ℝ)/M ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi.trans hM)
  have hu := (mark_upper b hm i).trans ((add_le_add (clock_mono b hi) h).trans (horizon_ge b n))
  rw [div_le_iff₀ (by positivity)] at hu
  exact_mod_cast hu

lemma code_mono (b M : ℕ) : Monotone (code b M) := by
  intro i j h
  exact Nat.findGreatest_mono (fun _ h' => le_trans h' h) h

lemma code_ge (hb : 0 < b) (hM : 0 < M) : i ≤ code b M j ↔ mark b M i ≤ j := by
  constructor
  · intro h
    exact ((mark_strict hb hM).monotone h).trans
      (Nat.findGreatest_spec (P := fun i => mark b M i ≤ j) (Nat.zero_le j) (show mark b M 0 ≤ j by simp))
  · intro h
    exact Nat.le_findGreatest (((mark_strict hb hM).id_le i).trans h) h

lemma code_lt (hb : 0 < b) (hM : 0 < M) : code b M j < i ↔ j < mark b M i :=
  lt_iff_lt_of_le_iff_le (code_ge hb hM)

lemma code_eq (hb : 0 < b) (hM : 0 < M) :
    code b M j = i ↔ mark b M i ≤ j ∧ j < mark b M (i+1) := by
  rw [← code_ge hb hM,← code_lt hb hM]
  omega

lemma code_fiber (hb : 0 < b) (hM : 0 < M) (h : mark b M (i+1) ≤ N) :
    Grid.fiber (code b M) N i = Ico (mark b M i) (mark b M (i+1)) := by
  ext j
  simp only [Grid.fiber,mem_filter,mem_range,code_eq hb hM,mem_Ico]
  exact and_iff_right_of_imp fun h' => h'.2.trans_le h

lemma code_width (hb : 0 < b) (hM : n+1 ≤ M) (hi : i ≤ n) :
    Grid.cellWidth (code b M) (horizon b n * M) M i = rounded b M i := by
  have hm : 0 < M := lt_of_lt_of_le (Nat.succ_pos n) hM
  rw [Grid.cellWidth,code_fiber hb hm (mark_bound b hM (Nat.succ_le_succ hi)),Nat.card_Ico,
    mark_succ,Nat.add_sub_cancel_left,rounded]

end
end FirstBatch.IV.ClockGrid
