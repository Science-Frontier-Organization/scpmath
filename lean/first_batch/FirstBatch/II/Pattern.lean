import FirstBatch.II.Families
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# The expressions, their exact integer costs and monotonicity

The length parameter counts columns. All recursive choices at length n
are represented by the nonempty sequences of child shapes of total length n.
-/

namespace FirstBatch.II
variable {I X Y : Type}

namespace Blocks

theorem sum_mono {f g : I → Nat} (h : ∀ i, f i ≤ g i) (t : Blocks I) :
    t.sum f ≤ t.sum g := by
  induction t with
  | last i => exact h i
  | cons i t ih => exact Nat.add_le_add (h i) ih

theorem sum_pos {f : I → Nat} (h : ∀ i, 0 < f i) (t : Blocks I) : 0 < t.sum f := by
  cases t with
  | last i => exact h i
  | cons i t => exact Nat.add_pos_left (h i) _

theorem least_mono {f g : I → Nat} (h : ∀ i, f i ≤ g i) (t : Blocks I) :
    t.least f ≤ t.least g := by
  induction t with
  | last i => exact h i
  | cons i t ih =>
    simp only [least]
    have := h i
    omega

theorem last_extend {n p s : I → Nat}
    (h : ∀ i, ∃ j, n j = n i + 1 ∧ p i ≤ p j ∧ s i ≤ s j) (t : Blocks I) :
    ∃ w : Blocks I, w.sum n = t.sum n + 1 ∧ t.sum p ≤ w.sum p ∧ t.least s ≤ w.least s := by
  induction t with
  | last i =>
    obtain ⟨j,a,b,c⟩ := h i
    exact ⟨.last j,a,b,c⟩
  | cons i t ih =>
    obtain ⟨w,a,b,c⟩ := ih
    refine ⟨.cons i w,?_,?_,?_⟩ <;> simp only [sum,least] <;> omega

end Blocks

/-- A fixed alphabet and a family of network shapes, for all lengths. -/
structure Pattern where
  X : Type
  Y : Type
  I : Type
  F : I → Chart X Y
  sep : Separated F
  reg : RegularCharts F
  every : ∀ n : Nat, 0 < n → ∃ i, (F i).len = n
  bound : ∀ i, (F i).net.cap ≤ (F i).len
  extend : ∀ i, ∃ j, (F j).len = (F i).len + 1 ∧ (F i).net.cap ≤ (F j).net.cap

namespace Pattern

variable (A : Pattern)

abbrev width (i : A.I) := (A.F i).len
abbrev value (i : A.I) := (A.F i).net.cap
abbrev task (n : Nat) := wordTask A.F n

noncomputable def k (n : Nat) : Nat := by
  classical
  exact Nat.findGreatest (fun m => ∃ i, A.width i = n ∧ A.value i = m) n

theorem maximum {n : Nat} (hn : 0 < n) : Maximum A.F n (A.k n) := by
  classical
  constructor
  · intro i h
    exact Nat.le_findGreatest ((A.bound i).trans_eq h) ⟨i,h,rfl⟩
  · obtain ⟨i,h⟩ := A.every n hn
    exact Nat.findGreatest_spec (P := fun m => ∃ i, A.width i = n ∧ A.value i = m)
      ((A.bound i).trans_eq h) ⟨i,h,rfl⟩

theorem k_pos {n : Nat} (hn : 0 < n) : 0 < A.k n := (A.maximum hn).positive
theorem k_le (n : Nat) : A.k n ≤ n := by
  classical
  exact Nat.findGreatest_le _

theorem value_le (i : A.I) : A.value i ≤ A.k (A.width i) :=
  (A.maximum (A.F i).pos).1 i rfl

theorem k_mono {m n : Nat} (h : m ≤ n) : A.k m ≤ A.k n := by
  by_cases hm : 0 < m
  · induction h with
    | refl => exact Nat.le_refl _
    | @step n h ih =>
      obtain ⟨i,hi,g⟩ := (A.maximum (hm.trans_le h)).2
      obtain ⟨j,hj,a⟩ := A.extend i
      rw [hi] at hj
      exact ih.trans (g ▸ a.trans ((A.maximum (Nat.succ_pos n)).1 _ hj))
  · have := A.k_le m
    omega

/-- The same fixed machine works at every positive length. -/
theorem synchronous :
    ∃ M : Machine (A.X × A.Y) (Option Bool),
      ∀ n (x : Word A.X n) (y : Word A.Y n) b,
        M.eval (x.val.zip y.val) = some b ↔ A.task n x y b := by
  obtain ⟨M,h⟩ := A.reg.machine A.sep
  exact ⟨M, fun _ x y b => (h _ b).trans (word_iff x y b)⟩

/-- Lemma 3. -/
theorem local_index {n : Nat} (hn : 0 < n) : SameCost (A.task n) (indexTask (A.k n)) :=
  A.sep.local (A.maximum hn)

def basePattern : Pattern where
  X := Bool
  Y := Bool
  I := Nat
  F := seeds
  sep := seeds_sep
  reg := seeds_reg
  every := fun n hn => ⟨n-1, show n - 1 + 1 = n by omega⟩
  bound := fun _ => Nat.le_refl _
  extend := fun i => ⟨i+1,rfl,Nat.le_succ _⟩

theorem stepExtend (F : I → Layer X Y)
    (h : ∀ i, ∃ j, (F j).len = (F i).len + 1 ∧ (F i).P.cap ≤ (F j).P.cap ∧
      (F i).S.cap ≤ (F j).S.cap) (t : Blocks I) :
    ∃ w, (Blocks.build F w).chart.len = (Blocks.build F t).chart.len + 1 ∧
      (Blocks.build F t).chart.net.cap ≤ (Blocks.build F w).chart.net.cap := by
  obtain ⟨w,a,b,c⟩ := Blocks.last_extend (n := fun i => (F i).len)
    (p := fun i => (F i).P.cap) (s := fun i => (F i).S.cap) h t
  refine ⟨w,?_,?_⟩
  · change (Blocks.build F w).len = (Blocks.build F t).len + 1
    rw [Blocks.build_len,Blocks.build_len,a]
  · rw [Blocks.build_cap,Blocks.build_cap]
    omega

theorem stepBound (F : I → Layer X Y) (h : ∀ i, (F i).P.cap ≤ (F i).len)
    (w : Blocks I) : (Blocks.build F w).chart.net.cap ≤ (Blocks.build F w).chart.len := by
  rw [Blocks.build_cap]
  change min _ _ ≤ (Blocks.build F w).len
  rw [Blocks.build_len]
  exact (Nat.min_le_left _ _).trans (Blocks.sum_mono h w)

def L : Pattern where
  X := NewX A.X
  Y := LY A.Y
  I := Blocks A.I
  F := liftL A.F
  sep := A.sep.liftL
  reg := A.reg.liftL
  every := by
    intro n hn
    obtain ⟨i,h⟩ := A.every n hn
    exact ⟨.last i,h⟩
  bound := stepBound (fun i => (A.F i).blockL) (fun i => (A.F i).pos)
  extend := stepExtend (fun i => (A.F i).blockL) (by
    intro i
    obtain ⟨j,a,b⟩ := A.extend i
    exact ⟨j,a,Nat.le_refl _,b⟩)

def R : Pattern where
  X := NewX A.X
  Y := RY A.Y
  I := Blocks A.I
  F := liftR A.F
  sep := A.sep.liftR
  reg := A.reg.liftR
  every := by
    intro n hn
    obtain ⟨i,h⟩ := A.every n hn
    exact ⟨.last i,h⟩
  bound := stepBound (fun i => (A.F i).blockR) A.bound
  extend := stepExtend (fun i => (A.F i).blockR) (by
    intro i
    obtain ⟨j,a,b⟩ := A.extend i
    exact ⟨j,a,b,show (A.F i).len ≤ (A.F j).len by omega⟩)

theorem L_len (t : Blocks A.I) : A.L.width t = t.sum A.width :=
  Blocks.build_len (fun i => (A.F i).blockL) t

theorem R_len (t : Blocks A.I) : A.R.width t = t.sum A.width :=
  Blocks.build_len (fun i => (A.F i).blockR) t

/-- Formula (3). -/
theorem L_value (t : Blocks A.I) :
    A.L.value t = min (t.sum (fun _ => 1)) (t.least A.value) :=
  Blocks.build_cap (fun i => (A.F i).blockL) t

/-- Formula (4). -/
theorem R_value (t : Blocks A.I) :
    A.R.value t = min (t.sum A.value) (t.least A.width) :=
  Blocks.build_cap (fun i => (A.F i).blockR) t

end Pattern

inductive Expr where
  | B
  | L (a : Expr)
  | R (a : Expr)

def Expr.compile : Expr → Pattern
  | .B => Pattern.basePattern
  | .L a => a.compile.L
  | .R a => a.compile.R

def Expr.depth : Expr → Nat
  | .B => 0
  | .L a | .R a => a.depth + 1

end FirstBatch.II
