import Std
/- No mathlib. Standalone formalization for SCPmath Phase 5:
   Triple coprime-period synchronization automata A_EQ(m1, m2, m3) (s = m1+m2+m3+6)
   and A_GT(m1, m2, m3) (s = m1+m2+m3+7) for pairwise coprime m1, m2, m3 >= 2:
   - All states reachable by unmarked trees of size <= 7.
   - Any common-shape triple witness for (A_i, B_j, C_k) eliminates all three
     mutually-exclusive shortcuts (L,T), (T,L), (U,L) and forces every leaf depth h >= 1
     to satisfy (h-1) mod m1 = i, (h-1) mod m2 = j, (h-1) mod m3 = k.
   - Target triple (a*, b*, c*) forces m1*m2*m3 | h, HS >= m1*m2*m3,
     size + 1 >= 2^(m1*m2*m3 + 1), attained by perfectShape (m1*m2*m3).
   - For EVERY skeleton S of ANY HS:
       * A_EQ yields <= leftDepth(S) + 2 answer tables (hence kappa_lin = infty).
       * A_GT yields <= leftDepth(S) + 3 answer tables (hence kappa_lin = infty).
   - For EVERY skeleton S with HS(S) <= m1*m2*m3:
       * A_EQ yields <= 4 distinct single-mark answer tables (including evalU = D rescues).
       * A_GT yields <= 5 distinct single-mark answer tables (including O-root all-ones).
   - For HS <= m1*m2*m3 + 1, repeating the perfect-tree (a*, b*, c*) triple along a left
     spine yields m + 1 pairwise distinct answer tables (EQ unit-pulse family for A_EQ,
     exact lower-triangular GT matrix for A_GT) of size 3 + m * 2^(m1*m2*m3 + 1). -/
namespace CoprimeTriple
set_option maxHeartbeats 4000000

/-! ## Basic tree, shape, path, and Horton-Strahler definitions -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

inductive Path where
  | here : Path
  | left : Path → Path
  | right : Path → Path
  deriving DecidableEq

def pathLen : Path → Nat
  | .here => 0
  | .left p => pathLen p + 1
  | .right p => pathLen p + 1

def IsLeafAt : Shape → Path → Prop
  | .leaf, .here => True
  | .node l _, .left p => IsLeafAt l p
  | .node _ r, .right p => IsLeafAt r p
  | _, _ => False

def spinePath : Nat → Path
  | 0 => .here
  | k + 1 => .left (spinePath k)

theorem spinePath_inj {j k : Nat} (h : spinePath j = spinePath k) : j = k := by
  induction j generalizing k with
  | zero => cases k with
    | zero => rfl
    | succ _ => simp [spinePath] at h
  | succ j ih => cases k with
    | zero => simp [spinePath] at h
    | succ k' =>
      simp only [spinePath, Path.left.injEq] at h
      exact congrArg Nat.succ (ih h)

def leftDepth : Shape → Nat
  | .leaf => 0
  | .node l _ => leftDepth l + 1

def rightSiblingAt : Shape → Nat → Option Shape
  | .leaf, _ => none
  | .node _ r, 0 => some r
  | .node l _, k + 1 => rightSiblingAt l k

def perfectShape : Nat → Shape
  | 0 => .leaf
  | k + 1 => .node (perfectShape k) (perfectShape k)

theorem perfectShape_hs (k : Nat) : (perfectShape k).hs = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [perfectShape, Shape.hs, ih, hsStep]

theorem perfectShape_size (k : Nat) : (perfectShape k).size + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [perfectShape, Shape.size]
    have hstep : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    omega

theorem hsStep_ge_of_le_both {a b d : Nat} (ha : d ≤ a) (hb : d ≤ b) :
    d + 1 ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hs_and_size_of_all_leaves_ge (s : Shape) (d : Nat)
    (h : ∀ p, IsLeafAt s p → d ≤ pathLen p) :
    d ≤ s.hs ∧ 2 ^ (d + 1) ≤ s.size + 1 := by
  induction s generalizing d with
  | leaf =>
    have hd : d ≤ 0 := h .here trivial
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨Nat.le_refl 0, by decide⟩
  | node l r ihl ihr =>
    cases d with
    | zero =>
      exact ⟨Nat.zero_le _, by
        have : 1 ≤ l.size := by cases l <;> simp [Shape.size] <;> omega
        have : 1 ≤ r.size := by cases r <;> simp [Shape.size] <;> omega
        simp [Shape.size]; omega⟩
    | succ d' =>
      have hl : ∀ p, IsLeafAt l p → d' ≤ pathLen p := by
        intro p hp
        have := h (.left p) hp
        simp [pathLen] at this
        omega
      have hr : ∀ p, IsLeafAt r p → d' ≤ pathLen p := by
        intro p hp
        have := h (.right p) hp
        simp [pathLen] at this
        omega
      obtain ⟨hhsL, hszL⟩ := ihl d' hl
      obtain ⟨hhsR, hszR⟩ := ihr d' hr
      constructor
      · exact hsStep_ge_of_le_both hhsL hhsR
      · simp only [Shape.size]
        have hstep : 2 ^ (d' + 1 + 1) = 2 ^ (d' + 1) * 2 := Nat.pow_succ 2 (d' + 1)
        omega

/-! ## Pairwise coprimality arithmetic -/

def Coprime (a b : Nat) : Prop := Nat.gcd a b = 1

private theorem bezout_aux (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  if ha : a = 0 then
    exact ⟨0, 1, by simp [ha]⟩
  else
    have _ : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
    obtain ⟨x, y, hxy⟩ := bezout_aux (b % a) a
    have hdiv : b % a + a * (b / a) = b := by
      have := Nat.div_add_mod b a
      omega
    have hdiv_int : ((b % a : Nat) : Int) + (a : Int) * ((b / a : Nat) : Int) = (b : Int) := by
      exact_mod_cast hdiv
    have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
      rw [← hdiv_int, Int.add_sub_cancel]
    refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
    rw [Nat.gcd_rec a b, hxy, hmod]
    calc x * ((b : Int) - (a : Int) * ((b / a : Nat) : Int)) + y * (a : Int)
      = (x * (b : Int) - x * ((a : Int) * ((b / a : Nat) : Int))) + y * (a : Int) := by
          rw [Int.mul_sub]
    _ = (y * (a : Int) - x * (((b / a : Nat) : Int) * (a : Int))) + x * (b : Int) := by
          rw [Int.mul_comm (a : Int) ((b / a : Nat) : Int)]; omega
    _ = (y - x * ((b / a : Nat) : Int)) * (a : Int) + x * (b : Int) := by
          rw [Int.sub_mul, Int.mul_assoc]
termination_by a

theorem coprime_mul_dvd {a b h : Nat} (hc : Coprime a b) (ha : a ∣ h) (hb : b ∣ h) :
    a * b ∣ h := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨x, y, hbez⟩ := bezout_aux a b
  rw [hc, Int.ofNat_one] at hbez
  have hak : (a : Int) * (k : Int) = (b : Int) * (j : Int) := by exact_mod_cast hj
  have hk_eq : (k : Int) = (b : Int) * (x * (j : Int) + y * (k : Int)) := by
    calc (k : Int)
      = 1 * (k : Int) := by rw [Int.one_mul]
    _ = (x * (a : Int) + y * (b : Int)) * (k : Int) := by rw [← hbez]
    _ = x * ((a : Int) * (k : Int)) + (b : Int) * (y * (k : Int)) := by
          rw [Int.add_mul, Int.mul_assoc x, Int.mul_assoc y, Int.mul_comm (b : Int) (k : Int),
              ← Int.mul_assoc y, Int.mul_comm (y * (k : Int)) (b : Int)]
    _ = x * ((b : Int) * (j : Int)) + (b : Int) * (y * (k : Int)) := by rw [hak]
    _ = (b : Int) * (x * (j : Int)) + (b : Int) * (y * (k : Int)) := by
          rw [← Int.mul_assoc x, Int.mul_comm x (b : Int), Int.mul_assoc (b : Int)]
    _ = (b : Int) * (x * (j : Int) + y * (k : Int)) := by rw [← Int.mul_add]
  have hdvd_nat : b ∣ k := Int.ofNat_dvd.mp ⟨_, hk_eq⟩
  obtain ⟨q, rfl⟩ := hdvd_nat
  exact ⟨q, by rw [Nat.mul_assoc]⟩

theorem coprime_mul_left {a b c : Nat} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  obtain ⟨x1, y1, h1⟩ := bezout_aux a c
  obtain ⟨x2, y2, h2⟩ := bezout_aux b c
  rw [hab, Int.ofNat_one] at h1
  rw [hbc, Int.ofNat_one] at h2
  let g := Nat.gcd (a * b) c
  have hg1 : g ∣ a * b := Nat.gcd_dvd_left (a * b) c
  have hg2 : g ∣ c := Nat.gcd_dvd_right (a * b) c
  obtain ⟨k1, hk1⟩ := hg1
  obtain ⟨k2, hk2⟩ := hg2
  have h1' : (1 : Int) = (x1 * x2) * ((a * b : Nat) : Int) + (y1 * x2 * (b : Int) + y2) * (c : Int) := by
    have hab_cast : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by exact_mod_cast rfl
    rw [hab_cast]
    calc (1 : Int)
      = 1 * 1 := by rfl
    _ = (x1 * (a : Int) + y1 * (c : Int)) * (x2 * (b : Int) + y2 * (c : Int)) := by rw [← h1, ← h2]
    _ = (x1 * (a : Int) + y1 * (c : Int)) * (x2 * (b : Int)) +
        (x1 * (a : Int) + y1 * (c : Int)) * (y2 * (c : Int)) := by rw [Int.mul_add]
    _ = (x1 * (a : Int)) * (x2 * (b : Int)) + (y1 * (c : Int)) * (x2 * (b : Int)) +
        1 * (y2 * (c : Int)) := by rw [Int.add_mul, ← h1]
    _ = (x1 * x2) * ((a : Int) * (b : Int)) + (y1 * x2 * (b : Int)) * (c : Int) +
        y2 * (c : Int) := by
        rw [Int.one_mul]
        have t1 : x1 * (a : Int) * (x2 * (b : Int)) = x1 * x2 * ((a : Int) * (b : Int)) := by ac_rfl
        have t2 : y1 * (c : Int) * (x2 * (b : Int)) = y1 * x2 * (b : Int) * (c : Int) := by ac_rfl
        rw [t1, t2]
    _ = (x1 * x2) * ((a : Int) * (b : Int)) + (y1 * x2 * (b : Int) + y2) * (c : Int) := by
        rw [Int.add_assoc, ← Int.add_mul]
  have hg_dvd_int : (g : Int) ∣ 1 := by
    have hgi1 : ((a * b : Nat) : Int) = (g : Int) * (k1 : Int) := by exact_mod_cast hk1
    have hgi2 : (c : Int) = (g : Int) * (k2 : Int) := by exact_mod_cast hk2
    refine ⟨x1 * x2 * (k1 : Int) + (y1 * x2 * (b : Int) + y2) * (k2 : Int), ?_⟩
    rw [h1', hgi1, hgi2]
    rw [Int.mul_add]
    have p1 : (g : Int) * (x1 * x2 * (k1 : Int)) = x1 * x2 * ((g : Int) * (k1 : Int)) := by ac_rfl
    have p2 : (g : Int) * ((y1 * x2 * (b : Int) + y2) * (k2 : Int)) =
        (y1 * x2 * (b : Int) + y2) * ((g : Int) * (k2 : Int)) := by ac_rfl
    rw [p1, p2]
  have hg_dvd : g ∣ 1 := Int.ofNat_dvd.mp hg_dvd_int
  exact Nat.eq_one_of_dvd_one hg_dvd

theorem coprime3_mul_dvd {m₁ m₂ m₃ h : Nat}
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (d1 : m₁ ∣ h) (d2 : m₂ ∣ h) (d3 : m₃ ∣ h) :
    m₁ * m₂ * m₃ ∣ h := by
  have d12 : m₁ * m₂ ∣ h := coprime_mul_dvd h12 d1 d2
  have hc12_3 : Coprime (m₁ * m₂) m₃ := coprime_mul_left h13 h23
  exact coprime_mul_dvd hc12_3 d12 d3

/-! ## Helper: at most one heavy right sibling along left spine when HS <= K -/

theorem two_heavy_right_siblings_gt {s : Shape} {K j₁ j₂ : Nat} {r₁ r₂ : Shape}
    (hlt : j₁ < j₂)
    (hr1 : rightSiblingAt s j₁ = some r₁) (hr2 : rightSiblingAt s j₂ = some r₂)
    (hhs1 : K ≤ r₁.hs) (hhs2 : K ≤ r₂.hs) :
    K + 1 ≤ s.hs := by
  induction s generalizing j₁ j₂ with
  | leaf => simp [rightSiblingAt] at hr1
  | node l r ihl _ =>
    cases j₁ with
    | zero =>
      simp only [rightSiblingAt, Option.some.injEq] at hr1
      subst hr1
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [rightSiblingAt] at hr2
        have hle_l : K ≤ l.hs := by
          have aux : ∀ (t : Shape) (k : Nat) (u : Shape), rightSiblingAt t k = some u → u.hs ≤ t.hs := by
            intro t
            induction t with
            | leaf => intro k u hu; simp [rightSiblingAt] at hu
            | node tl tr ihtl _ =>
              intro k u hu
              cases k with
              | zero =>
                simp only [rightSiblingAt, Option.some.injEq] at hu
                subst hu
                exact hsStep_ge_right tl.hs tr.hs
              | succ k' =>
                simp only [rightSiblingAt] at hu
                exact Nat.le_trans (ihtl k' u hu) (hsStep_ge_left tl.hs tr.hs)
          exact Nat.le_trans hhs2 (aux l j₂' r₂ hr2)
        exact hsStep_ge_of_le_both hle_l hhs1
    | succ j₁' =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [rightSiblingAt] at hr1 hr2
        have hl := ihl (by omega) hr1 hr2
        exact Nat.le_trans hl (hsStep_ge_left l.hs r.hs)

/-! ## Parameterized triple coprime automaton (A_EQ and A_GT) -/

inductive TState (m₁ m₂ m₃ : Nat) where
  | L : TState m₁ m₂ m₃
  | T : TState m₁ m₂ m₃
  | U : TState m₁ m₂ m₃
  | Z : TState m₁ m₂ m₃
  | O : TState m₁ m₂ m₃
  | Y : TState m₁ m₂ m₃
  | D : TState m₁ m₂ m₃
  | A (i : Fin m₁) : TState m₁ m₂ m₃
  | B (j : Fin m₂) : TState m₁ m₂ m₃
  | C (k : Fin m₃) : TState m₁ m₂ m₃
  deriving DecidableEq

inductive TSym (m₁ m₂ m₃ : Nat) where
  | cT : TSym m₁ m₂ m₃
  | cU : TSym m₁ m₂ m₃
  | cZ : TSym m₁ m₂ m₃
  | cO : TSym m₁ m₂ m₃
  | cY : TSym m₁ m₂ m₃
  | cD : TSym m₁ m₂ m₃
  | cA (i : Fin m₁) : TSym m₁ m₂ m₃
  | cB (j : Fin m₂) : TSym m₁ m₂ m₃
  | cC (k : Fin m₃) : TSym m₁ m₂ m₃
  deriving DecidableEq

-- Note: `isGT = false` gives A_EQ (where state O and symbol cO are excluded by subtype / dead);
-- `isGT = true` gives A_GT (all states including O reachable in <= 7 nodes).
def outState {m₁ m₂ m₃ : Nat} : TState m₁ m₂ m₃ → Bool
  | .Y => true
  | _ => false

def isTgt {m : Nat} (i : Fin m) : Bool := decide (i.val + 1 = m)

def stepU (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) : TState m₁ m₂ m₃ :=
  match ql, qr with
  | .L, .L =>
    match x with
    | .cT => .T
    | .cZ => .Z
    | .cO => if isGT then .O else .D
    | .cY => .Y
    | .cA i => if i.val = 0 then .A i else .D
    | .cB j => if j.val = 0 then .B j else .D
    | .cC k => if k.val = 0 then .C k else .D
    | _ => .D
  | .L, .T =>
    match x with
    | .cU => .U
    | .cA i => .A i
    | _ => .D
  | .T, .L =>
    match x with
    | .cB j => .B j
    | _ => .D
  | .U, .L =>
    match x with
    | .cC k => .C k
    | _ => .D
  | .A i₁, .A i₂ =>
    if i₁.val = i₂.val then
      .A ⟨(i₁.val + 1) % m₁, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)⟩
    else .D
  | .B j₁, .B j₂ =>
    if j₁.val = j₂.val then
      .B ⟨(j₁.val + 1) % m₂, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt)⟩
    else .D
  | .C k₁, .C k₂ =>
    if k₁.val = k₂.val then
      .C ⟨(k₁.val + 1) % m₃, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k₁.isLt)⟩
    else .D
  | .Z, .A r => if isTgt r then .Z else .D
  | .Z, .B r => if isGT && isTgt r then .O else .D
  | .O, .C r => if isGT && isTgt r then .O else .D
  | .Y, .C r => if isTgt r then .Y else .D
  | _, _ => .D

def stepM (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) : TState m₁ m₂ m₃ :=
  match ql, qr with
  | .Z, .B r => if isTgt r then .Y else .D
  | .O, .C r => if isGT && isTgt r then .Y else .D
  | _, _ => .D

def evalU (isGT : Bool) (m₁ m₂ m₃ : Nat) : Tree (TSym m₁ m₂ m₃) → TState m₁ m₂ m₃
  | .leaf _ => .L
  | .node x l r => stepU isGT m₁ m₂ m₃ (evalU isGT m₁ m₂ m₃ l) (evalU isGT m₁ m₂ m₃ r) x

def evalM (isGT : Bool) (m₁ m₂ m₃ : Nat) : Tree (TSym m₁ m₂ m₃) → Path → TState m₁ m₂ m₃
  | .leaf _, _ => .D
  | .node _ l r, .here => stepM isGT m₁ m₂ m₃ (evalU isGT m₁ m₂ m₃ l) (evalU isGT m₁ m₂ m₃ r)
  | .node x l r, .left p => stepU isGT m₁ m₂ m₃ (evalM isGT m₁ m₂ m₃ l p) (evalU isGT m₁ m₂ m₃ r) x
  | .node x l r, .right p => stepU isGT m₁ m₂ m₃ (evalU isGT m₁ m₂ m₃ l) (evalM isGT m₁ m₂ m₃ r p) x

def ansTable (isGT : Bool) (m₁ m₂ m₃ : Nat) (t : Tree (TSym m₁ m₂ m₃)) : Option Path → Bool
  | none => outState (evalU isGT m₁ m₂ m₃ t)
  | some p => outState (evalM isGT m₁ m₂ m₃ t p)

/-! ## Part 1: All states reachable in <= 7 nodes -/

def leafD {m₁ m₂ m₃ : Nat} : Tree (TSym m₁ m₂ m₃) := .leaf .cD
def treeT {m₁ m₂ m₃ : Nat} : Tree (TSym m₁ m₂ m₃) := .node .cT leafD leafD
def treeU {m₁ m₂ m₃ : Nat} : Tree (TSym m₁ m₂ m₃) := .node .cU leafD treeT

theorem all_states_reachable_le_7 (isGT : Bool) (m₁ m₂ m₃ : Nat) (q : TState m₁ m₂ m₃)
    (hO : isGT = false → q ≠ .O) :
    ∃ t : Tree (TSym m₁ m₂ m₃), t.shape.size ≤ 7 ∧ evalU isGT m₁ m₂ m₃ t = q := by
  cases q with
  | L => exact ⟨leafD, by simp [leafD, Tree.shape, Shape.size], rfl⟩
  | T => exact ⟨treeT, by simp [treeT, leafD, Tree.shape, Shape.size], rfl⟩
  | U => exact ⟨treeU, by simp [treeU, treeT, leafD, Tree.shape, Shape.size], rfl⟩
  | Z => exact ⟨.node .cZ leafD leafD, by simp [leafD, Tree.shape, Shape.size], rfl⟩
  | O =>
    cases isGT with
    | false => exact False.elim (hO rfl rfl)
    | true => exact ⟨.node .cO leafD leafD, by simp [leafD, Tree.shape, Shape.size], rfl⟩
  | Y => exact ⟨.node .cY leafD leafD, by simp [leafD, Tree.shape, Shape.size], rfl⟩
  | D => exact ⟨.node .cD leafD leafD, by simp [leafD, Tree.shape, Shape.size], rfl⟩
  | A i => exact ⟨.node (.cA i) leafD treeT, by simp [treeT, leafD, Tree.shape, Shape.size], rfl⟩
  | B j => exact ⟨.node (.cB j) treeT leafD, by simp [treeT, leafD, Tree.shape, Shape.size], rfl⟩
  | C k => exact ⟨.node (.cC k) treeU leafD, by simp [treeU, treeT, leafD, Tree.shape, Shape.size], rfl⟩

/-! ## Part 2: Common-shape triple congruence & shortcut elimination -/

theorem evalU_eq_L_iff_leaf (isGT : Bool) (m₁ m₂ m₃ : Nat) (t : Tree (TSym m₁ m₂ m₃)) :
    evalU isGT m₁ m₂ m₃ t = .L ↔ t.shape = .leaf := by
  cases t with
  | leaf _ => simp [evalU, Tree.shape]
  | node x l r =>
    simp only [evalU, Tree.shape, reduceCtorEq, iff_false]
    unfold stepU
    cases evalU isGT m₁ m₂ m₃ l <;> cases evalU isGT m₁ m₂ m₃ r <;> dsimp only <;>
      first
      | exact TState.noConfusion
      | (cases x <;> dsimp only <;> first | exact TState.noConfusion | (split <;> exact TState.noConfusion))
      | (split <;> exact TState.noConfusion)

theorem stepU_eq_A_cases {isGT : Bool} {m₁ m₂ m₃ : Nat} {ql qr : TState m₁ m₂ m₃}
    {x : TSym m₁ m₂ m₃} {i : Fin m₁}
    (h : stepU isGT m₁ m₂ m₃ ql qr x = .A i) :
    (ql = .L ∧ qr = .L ∧ i.val = 0) ∨
    (ql = .L ∧ qr = .T) ∨
    (∃ i' : Fin m₁, ql = .A i' ∧ qr = .A i' ∧ (i'.val + 1) % m₁ = i.val) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  all_goals first
    | exact False.elim (TState.noConfusion h)
    | (split at h <;> exact False.elim (TState.noConfusion h))
    | skip
  · -- L, L
    cases x <;> dsimp only at h
    all_goals first
      | exact False.elim (TState.noConfusion h)
      | (split at h <;> exact False.elim (TState.noConfusion h))
      | skip
    rename_i i0
    by_cases h0 : i0.val = 0
    · simp only [h0, ite_true, TState.A.injEq] at h
      exact Or.inl ⟨rfl, rfl, by rw [← h]; exact h0⟩
    · simp [h0] at h
  · -- L, T
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · -- A, A
    rename_i i₁ i₂
    by_cases heq : i₁.val = i₂.val
    · simp only [heq, ite_true, TState.A.injEq] at h
      have hfin : i₁ = i₂ := Fin.ext heq
      subst hfin
      refine Or.inr (Or.inr ⟨i₁, rfl, rfl, ?_⟩)
      exact congrArg Fin.val h
    · simp [heq] at h

theorem stepU_eq_B_cases {isGT : Bool} {m₁ m₂ m₃ : Nat} {ql qr : TState m₁ m₂ m₃}
    {x : TSym m₁ m₂ m₃} {j : Fin m₂}
    (h : stepU isGT m₁ m₂ m₃ ql qr x = .B j) :
    (ql = .L ∧ qr = .L ∧ j.val = 0) ∨
    (ql = .T ∧ qr = .L) ∨
    (∃ j' : Fin m₂, ql = .B j' ∧ qr = .B j' ∧ (j'.val + 1) % m₂ = j.val) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  all_goals first
    | exact False.elim (TState.noConfusion h)
    | (split at h <;> exact False.elim (TState.noConfusion h))
    | skip
  · -- L, L
    cases x <;> dsimp only at h
    all_goals first
      | exact False.elim (TState.noConfusion h)
      | (split at h <;> exact False.elim (TState.noConfusion h))
      | skip
    rename_i j0
    by_cases h0 : j0.val = 0
    · simp only [h0, ite_true, TState.B.injEq] at h
      exact Or.inl ⟨rfl, rfl, by rw [← h]; exact h0⟩
    · simp [h0] at h
  · -- T, L
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · -- B, B
    rename_i j₁ j₂
    by_cases heq : j₁.val = j₂.val
    · simp only [heq, ite_true, TState.B.injEq] at h
      have hfin : j₁ = j₂ := Fin.ext heq
      subst hfin
      refine Or.inr (Or.inr ⟨j₁, rfl, rfl, ?_⟩)
      exact congrArg Fin.val h
    · simp [heq] at h

theorem stepU_eq_C_cases {isGT : Bool} {m₁ m₂ m₃ : Nat} {ql qr : TState m₁ m₂ m₃}
    {x : TSym m₁ m₂ m₃} {k : Fin m₃}
    (h : stepU isGT m₁ m₂ m₃ ql qr x = .C k) :
    (ql = .L ∧ qr = .L ∧ k.val = 0) ∨
    (ql = .U ∧ qr = .L) ∨
    (∃ k' : Fin m₃, ql = .C k' ∧ qr = .C k' ∧ (k'.val + 1) % m₃ = k.val) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  all_goals first
    | exact False.elim (TState.noConfusion h)
    | (split at h <;> exact False.elim (TState.noConfusion h))
    | skip
  · -- L, L
    cases x <;> dsimp only at h
    all_goals first
      | exact False.elim (TState.noConfusion h)
      | (split at h <;> exact False.elim (TState.noConfusion h))
      | skip
    rename_i k0
    by_cases h0 : k0.val = 0
    · simp only [h0, ite_true, TState.C.injEq] at h
      exact Or.inl ⟨rfl, rfl, by rw [← h]; exact h0⟩
    · simp [h0] at h
  · -- U, L
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · -- C, C
    rename_i k₁ k₂
    by_cases heq : k₁.val = k₂.val
    · simp only [heq, ite_true, TState.C.injEq] at h
      have hfin : k₁ = k₂ := Fin.ext heq
      subst hfin
      refine Or.inr (Or.inr ⟨k₁, rfl, rfl, ?_⟩)
      exact congrArg Fin.val h
    · simp [heq] at h

theorem triple_leaf_congruence {isGT : Bool} {m₁ m₂ m₃ : Nat}
    (t₁ t₂ t₃ : Tree (TSym m₁ m₂ m₃))
    (hsh12 : t₁.shape = t₂.shape) (hsh13 : t₁.shape = t₃.shape)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃)
    (h1 : evalU isGT m₁ m₂ m₃ t₁ = .A i)
    (h2 : evalU isGT m₁ m₂ m₃ t₂ = .B j)
    (h3 : evalU isGT m₁ m₂ m₃ t₃ = .C k) :
    ∀ p, IsLeafAt t₁.shape p →
      1 ≤ pathLen p ∧
      (pathLen p - 1) % m₁ = i.val ∧
      (pathLen p - 1) % m₂ = j.val ∧
      (pathLen p - 1) % m₃ = k.val := by
  induction t₁ generalizing t₂ t₃ i j k with
  | leaf _ => simp [evalU] at h1
  | node x₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [Tree.shape] at hsh12
    | node x₂ l₂ r₂ =>
      cases t₃ with
      | leaf _ => simp [Tree.shape] at hsh13
      | node x₃ l₃ r₃ =>
        simp only [Tree.shape, Shape.node.injEq] at hsh12 hsh13
        rcases hsh12 with ⟨hl12, hr12⟩
        rcases hsh13 with ⟨hl13, hr13⟩
        simp only [evalU] at h1 h2 h3
        have hcA := stepU_eq_A_cases h1
        have hcB := stepU_eq_B_cases h2
        have hcC := stepU_eq_C_cases h3
        -- Compare shapes of children via evalU = L <-> shape = leaf!
        rcases hcA with ⟨hL1, hR1, hi0⟩ | ⟨hL1, hT1⟩ | ⟨i', hA1L, hA1R, hi'⟩
        · -- A used (L, L) => both children are leaves!
          have hsl : l₁.shape = .leaf := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₁).mp hL1
          have hsr : r₁.shape = .leaf := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₁).mp hR1
          have hL2 : evalU isGT m₁ m₂ m₃ l₂ = .L := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₂).mpr (hl12.symm.trans hsl)
          have hR2 : evalU isGT m₁ m₂ m₃ r₂ = .L := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₂).mpr (hr12.symm.trans hsr)
          have hL3 : evalU isGT m₁ m₂ m₃ l₃ = .L := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₃).mpr (hl13.symm.trans hsl)
          have hR3 : evalU isGT m₁ m₂ m₃ r₃ = .L := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₃).mpr (hr13.symm.trans hsr)
          have hj0 : j.val = 0 := by
            rcases hcB with ⟨_, _, h0⟩ | ⟨hT2, _⟩ | ⟨j', hB2, _, _⟩
            · exact h0
            · rw [hL2] at hT2; cases hT2
            · rw [hL2] at hB2; cases hB2
          have hk0 : k.val = 0 := by
            rcases hcC with ⟨_, _, h0⟩ | ⟨hU3, _⟩ | ⟨k', hC3, _, _⟩
            · exact h0
            · rw [hL3] at hU3; cases hU3
            · rw [hL3] at hC3; cases hC3
          intro p hp
          cases p with
          | here => simp [Tree.shape, IsLeafAt] at hp
          | left p' =>
            simp only [Tree.shape, IsLeafAt, hsl] at hp
            cases p' with
            | here => simp [pathLen, hi0, hj0, hk0]
            | left _ => simp [IsLeafAt] at hp
            | right _ => simp [IsLeafAt] at hp
          | right p' =>
            simp only [Tree.shape, IsLeafAt, hsr] at hp
            cases p' with
            | here => simp [pathLen, hi0, hj0, hk0]
            | left _ => simp [IsLeafAt] at hp
            | right _ => simp [IsLeafAt] at hp
        · -- A used (L, T) => l₁ is leaf, r₁ is non-leaf! Impossible for B!
          have hsl : l₁.shape = .leaf := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₁).mp hL1
          have hsr : r₁.shape ≠ .leaf := by
            intro hleaf
            have := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₁).mpr hleaf
            rw [hT1] at this; cases this
          have hL2 : evalU isGT m₁ m₂ m₃ l₂ = .L := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₂).mpr (hl12.symm.trans hsl)
          have hR2 : evalU isGT m₁ m₂ m₃ r₂ ≠ .L := by
            intro hrl
            exact hsr (hr12.trans ((evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₂).mp hrl))
          rcases hcB with ⟨_, hRL2, _⟩ | ⟨hT2, _⟩ | ⟨j', hB2, _, _⟩
          · exact False.elim (hR2 hRL2)
          · rw [hL2] at hT2; cases hT2
          · rw [hL2] at hB2; cases hB2
        · -- A used (A i', A i') => BOTH children are non-leaves! Forces B=(B j',B j') and C=(C k',C k')!
          have hsl : l₁.shape ≠ .leaf := by
            intro hleaf; have := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₁).mpr hleaf; rw [hA1L] at this; cases this
          have hsr : r₁.shape ≠ .leaf := by
            intro hleaf; have := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₁).mpr hleaf; rw [hA1R] at this; cases this
          have hL2 : evalU isGT m₁ m₂ m₃ l₂ ≠ .L := fun h => hsl (hl12.trans ((evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₂).mp h))
          have hR2 : evalU isGT m₁ m₂ m₃ r₂ ≠ .L := fun h => hsr (hr12.trans ((evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₂).mp h))
          have hL3 : evalU isGT m₁ m₂ m₃ l₃ ≠ .L := fun h => hsl (hl13.trans ((evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l₃).mp h))
          have hR3 : evalU isGT m₁ m₂ m₃ r₃ ≠ .L := fun h => hsr (hr13.trans ((evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ r₃).mp h))
          obtain ⟨j', hB2L, hB2R, hj'⟩ : ∃ j', evalU isGT m₁ m₂ m₃ l₂ = .B j' ∧ evalU isGT m₁ m₂ m₃ r₂ = .B j' ∧ (j'.val + 1) % m₂ = j.val := by
            rcases hcB with ⟨h, _, _⟩ | ⟨_, h⟩ | h
            · exact False.elim (hL2 h)
            · exact False.elim (hR2 h)
            · exact h
          obtain ⟨k', hC3L, hC3R, hk'⟩ : ∃ k', evalU isGT m₁ m₂ m₃ l₃ = .C k' ∧ evalU isGT m₁ m₂ m₃ r₃ = .C k' ∧ (k'.val + 1) % m₃ = k.val := by
            rcases hcC with ⟨h, _, _⟩ | ⟨_, h⟩ | h
            · exact False.elim (hL3 h)
            · exact False.elim (hR3 h)
            · exact h
          intro p hp
          cases p with
          | here => simp [Tree.shape, IsLeafAt] at hp
          | left p' =>
            simp only [Tree.shape, IsLeafAt] at hp
            obtain ⟨hlen, hm1, hm2, hm3⟩ := ihl l₂ l₃ hl12 hl13 i' j' k' hA1L hB2L hC3L p' hp
            refine ⟨by simp [pathLen], ?_, ?_, ?_⟩
            · have : pathLen (.left p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm1, ← Nat.mod_eq_of_lt i'.isLt, ← Nat.add_mod, hi']
            · have : pathLen (.left p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm2, ← Nat.mod_eq_of_lt j'.isLt, ← Nat.add_mod, hj']
            · have : pathLen (.left p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm3, ← Nat.mod_eq_of_lt k'.isLt, ← Nat.add_mod, hk']
          | right p' =>
            simp only [Tree.shape, IsLeafAt] at hp
            obtain ⟨hlen, hm1, hm2, hm3⟩ := ihr r₂ r₃ hr12 hr13 i' j' k' hA1R hB2R hC3R p' hp
            refine ⟨by simp [pathLen], ?_, ?_, ?_⟩
            · have : pathLen (.right p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm1, ← Nat.mod_eq_of_lt i'.isLt, ← Nat.add_mod, hi']
            · have : pathLen (.right p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm2, ← Nat.mod_eq_of_lt j'.isLt, ← Nat.add_mod, hj']
            · have : pathLen (.right p') - 1 = (pathLen p' - 1) + 1 := by simp [pathLen]; omega
              rw [this, Nat.add_mod, hm3, ← Nat.mod_eq_of_lt k'.isLt, ← Nat.add_mod, hk']

def tgtFin {m : Nat} (hm : 2 ≤ m) : Fin m := ⟨m - 1, by omega⟩

theorem target_triple_hs_size_ge {isGT : Bool} {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (t₁ t₂ t₃ : Tree (TSym m₁ m₂ m₃))
    (hsh12 : t₁.shape = t₂.shape) (hsh13 : t₁.shape = t₃.shape)
    (h1 : evalU isGT m₁ m₂ m₃ t₁ = .A (tgtFin hm1))
    (h2 : evalU isGT m₁ m₂ m₃ t₂ = .B (tgtFin hm2))
    (h3 : evalU isGT m₁ m₂ m₃ t₃ = .C (tgtFin hm3)) :
    m₁ * m₂ * m₃ ≤ t₁.shape.hs ∧ 2 ^ (m₁ * m₂ * m₃ + 1) ≤ t₁.shape.size + 1 := by
  have hall : ∀ p, IsLeafAt t₁.shape p → m₁ * m₂ * m₃ ≤ pathLen p := by
    intro p hp
    obtain ⟨hpos, c1, c2, c3⟩ := triple_leaf_congruence t₁ t₂ t₃ hsh12 hsh13
      (tgtFin hm1) (tgtFin hm2) (tgtFin hm3) h1 h2 h3 p hp
    simp only [tgtFin] at c1 c2 c3
    have d1 : m₁ ∣ pathLen p := by
      have : pathLen p % m₁ = ((pathLen p - 1) + 1) % m₁ := by congr 1; omega
      rw [Nat.dvd_iff_mod_eq_zero, this, Nat.add_mod, c1]
      have : (m₁ - 1 + 1 % m₁) % m₁ = 0 := by
        have hmod1 : 1 % m₁ = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1]
        have : m₁ - 1 + 1 = m₁ := by omega
        rw [this, Nat.mod_self]
      exact this
    have d2 : m₂ ∣ pathLen p := by
      have : pathLen p % m₂ = ((pathLen p - 1) + 1) % m₂ := by congr 1; omega
      rw [Nat.dvd_iff_mod_eq_zero, this, Nat.add_mod, c2]
      have hmod1 : 1 % m₂ = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      have : m₂ - 1 + 1 = m₂ := by omega
      rw [this, Nat.mod_self]
    have d3 : m₃ ∣ pathLen p := by
      have : pathLen p % m₃ = ((pathLen p - 1) + 1) % m₃ := by congr 1; omega
      rw [Nat.dvd_iff_mod_eq_zero, this, Nat.add_mod, c3]
      have hmod1 : 1 % m₃ = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      have : m₃ - 1 + 1 = m₃ := by omega
      rw [this, Nat.mod_self]
    have dprod : m₁ * m₂ * m₃ ∣ pathLen p := coprime3_mul_dvd h12 h13 h23 d1 d2 d3
    exact Nat.le_of_dvd (by omega) dprod
  exact hs_and_size_of_all_leaves_ge t₁.shape (m₁ * m₂ * m₃) hall

/-! ## Part 3: Perfect tree attains the exact triple witness -/

def perfectTreeA (m₁ m₂ m₃ : Nat) (hm1 : 2 ≤ m₁) : Nat → Tree (TSym m₁ m₂ m₃)
  | 0 => .leaf .cD
  | 1 => .node (.cA ⟨0, by omega⟩) (.leaf .cD) (.leaf .cD)
  | d + 2 => .node .cD (perfectTreeA m₁ m₂ m₃ hm1 (d + 1)) (perfectTreeA m₁ m₂ m₃ hm1 (d + 1))

def perfectTreeB (m₁ m₂ m₃ : Nat) (hm2 : 2 ≤ m₂) : Nat → Tree (TSym m₁ m₂ m₃)
  | 0 => .leaf .cD
  | 1 => .node (.cB ⟨0, by omega⟩) (.leaf .cD) (.leaf .cD)
  | d + 2 => .node .cD (perfectTreeB m₁ m₂ m₃ hm2 (d + 1)) (perfectTreeB m₁ m₂ m₃ hm2 (d + 1))

def perfectTreeC (m₁ m₂ m₃ : Nat) (hm3 : 2 ≤ m₃) : Nat → Tree (TSym m₁ m₂ m₃)
  | 0 => .leaf .cD
  | 1 => .node (.cC ⟨0, by omega⟩) (.leaf .cD) (.leaf .cD)
  | d + 2 => .node .cD (perfectTreeC m₁ m₂ m₃ hm3 (d + 1)) (perfectTreeC m₁ m₂ m₃ hm3 (d + 1))

theorem perfectTreeA_shape (m₁ m₂ m₃ : Nat) (hm1 : 2 ≤ m₁) (d : Nat) :
    (perfectTreeA m₁ m₂ m₃ hm1 d).shape = perfectShape d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d' => simp [perfectTreeA, Tree.shape, perfectShape, ih]

theorem perfectTreeB_shape (m₁ m₂ m₃ : Nat) (hm2 : 2 ≤ m₂) (d : Nat) :
    (perfectTreeB m₁ m₂ m₃ hm2 d).shape = perfectShape d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d' => simp [perfectTreeB, Tree.shape, perfectShape, ih]

theorem perfectTreeC_shape (m₁ m₂ m₃ : Nat) (hm3 : 2 ≤ m₃) (d : Nat) :
    (perfectTreeC m₁ m₂ m₃ hm3 d).shape = perfectShape d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d' => simp [perfectTreeC, Tree.shape, perfectShape, ih]

theorem perfectTreeA_evalU (isGT : Bool) (m₁ m₂ m₃ : Nat) (hm1 : 2 ≤ m₁) (d : Nat) :
    evalU isGT m₁ m₂ m₃ (perfectTreeA m₁ m₂ m₃ hm1 (d + 1)) =
      .A ⟨d % m₁, Nat.mod_lt d (by omega)⟩ := by
  induction d with
  | zero =>
    simp [perfectTreeA, evalU, stepU]
  | succ d ih =>
    simp only [perfectTreeA, evalU, ih, stepU, ite_true, TState.A.injEq]
    apply Fin.ext
    simp only [Nat.add_mod, Nat.mod_mod]

theorem perfectTreeB_evalU (isGT : Bool) (m₁ m₂ m₃ : Nat) (hm2 : 2 ≤ m₂) (d : Nat) :
    evalU isGT m₁ m₂ m₃ (perfectTreeB m₁ m₂ m₃ hm2 (d + 1)) =
      .B ⟨d % m₂, Nat.mod_lt d (by omega)⟩ := by
  induction d with
  | zero =>
    simp [perfectTreeB, evalU, stepU]
  | succ d ih =>
    simp only [perfectTreeB, evalU, ih, stepU, ite_true, TState.B.injEq]
    apply Fin.ext
    simp only [Nat.add_mod, Nat.mod_mod]

theorem perfectTreeC_evalU (isGT : Bool) (m₁ m₂ m₃ : Nat) (hm3 : 2 ≤ m₃) (d : Nat) :
    evalU isGT m₁ m₂ m₃ (perfectTreeC m₁ m₂ m₃ hm3 (d + 1)) =
      .C ⟨d % m₃, Nat.mod_lt d (by omega)⟩ := by
  induction d with
  | zero =>
    simp [perfectTreeC, evalU, stepU]
  | succ d ih =>
    simp only [perfectTreeC, evalU, ih, stepU, ite_true, TState.C.injEq]
    apply Fin.ext
    simp only [Nat.add_mod, Nat.mod_mod]

private theorem prod_pred_mod {a b : Nat} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (a * b - 1) % a = a - 1 := by
  have h1a : 1 ≤ a := by omega
  have hpos : 1 ≤ a * b := Nat.mul_le_mul h1a hb
  have hrew : a * b - 1 = a * (b - 1) + (a - 1) := by
    have : b = (b - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
    omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem perfect_attains_target_triple (isGT : Bool) {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃) :
    let P := m₁ * m₂ * m₃
    let tA := perfectTreeA m₁ m₂ m₃ hm1 P
    let tB := perfectTreeB m₁ m₂ m₃ hm2 P
    let tC := perfectTreeC m₁ m₂ m₃ hm3 P
    tA.shape = perfectShape P ∧ tB.shape = perfectShape P ∧ tC.shape = perfectShape P ∧
    tA.shape.hs = P ∧ tA.shape.size + 1 = 2 ^ (P + 1) ∧
    evalU isGT m₁ m₂ m₃ tA = .A (tgtFin hm1) ∧
    evalU isGT m₁ m₂ m₃ tB = .B (tgtFin hm2) ∧
    evalU isGT m₁ m₂ m₃ tC = .C (tgtFin hm3) := by
  have hPpos : 1 ≤ m₁ * m₂ * m₃ := by
    have h12 : 4 ≤ m₁ * m₂ := Nat.mul_le_mul hm1 hm2
    have h123 : 8 ≤ m₁ * m₂ * m₃ := Nat.mul_le_mul h12 hm3
    omega
  have hPeq : m₁ * m₂ * m₃ = (m₁ * m₂ * m₃ - 1) + 1 := by omega
  have h1m1 : 1 ≤ m₁ := by omega
  have h1m2 : 1 ≤ m₂ := by omega
  have h1m3 : 1 ≤ m₃ := by omega
  refine ⟨perfectTreeA_shape _ _ _ hm1 _, perfectTreeB_shape _ _ _ hm2 _,
          perfectTreeC_shape _ _ _ hm3 _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [perfectTreeA_shape, perfectShape_hs]
  · rw [perfectTreeA_shape, perfectShape_size]
  · rw [hPeq, perfectTreeA_evalU]
    congr 1; apply Fin.ext
    have hmul : m₁ * m₂ * m₃ = m₁ * (m₂ * m₃) := Nat.mul_assoc m₁ m₂ m₃
    have hb : 1 ≤ m₂ * m₃ := Nat.mul_le_mul h1m2 h1m3
    change (m₁ * m₂ * m₃ - 1) % m₁ = m₁ - 1
    rw [hmul, prod_pred_mod hm1 hb]
  · rw [hPeq, perfectTreeB_evalU]
    congr 1; apply Fin.ext
    have hmul : m₁ * m₂ * m₃ = m₂ * (m₁ * m₃) := by rw [Nat.mul_comm m₁ m₂, Nat.mul_assoc]
    have hb : 1 ≤ m₁ * m₃ := Nat.mul_le_mul h1m1 h1m3
    change (m₁ * m₂ * m₃ - 1) % m₂ = m₂ - 1
    rw [hmul, prod_pred_mod hm2 hb]
  · rw [hPeq, perfectTreeC_evalU]
    congr 1; apply Fin.ext
    have hmul : m₁ * m₂ * m₃ = m₃ * (m₁ * m₂) := Nat.mul_comm (m₁ * m₂) m₃
    have hb : 1 ≤ m₁ * m₂ := Nat.mul_le_mul h1m1 h1m2
    change (m₁ * m₂ * m₃ - 1) % m₃ = m₃ - 1
    rw [hmul, prod_pred_mod hm3 hb]

/-! ## Part 4: Global answer-table structure (for ANY HS -> kappa_lin = infty!)
    and constant table upper bounds (<= 4 for A_EQ, <= 5 for A_GT) at HS <= m1*m2*m3 -/

def allFalseTable : Option Path → Bool := fun _ => false

def onlyUnmarkedTable : Option Path → Bool
  | none => true
  | some _ => false

def unitSpineTable (k : Nat) : Option Path → Bool
  | none => false
  | some p => p == spinePath k

def prefixSpineTable (k : Nat) : Option Path → Bool
  | none => false
  | some p => (List.range (k + 1)).any (fun i => p == spinePath i)

private theorem stepU_Y_or_D_right_eq_D (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) (hr : qr = .Y ∨ qr = .D) :
    stepU isGT m₁ m₂ m₃ ql qr x = .D := by
  rcases hr with rfl | rfl <;> cases ql <;> rfl

private theorem stepU_Y_or_D_left_Y_or_D (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) (hl : ql = .Y ∨ ql = .D) :
    stepU isGT m₁ m₂ m₃ ql qr x = .Y ∨ stepU isGT m₁ m₂ m₃ ql qr x = .D := by
  rcases hl with rfl | rfl
  · cases qr <;> simp [stepU]
    all_goals (split <;> simp)
  · cases qr <;> simp [stepU]

private theorem stepM_Y_or_D (isGT : Bool) (m₁ m₂ m₃ : Nat) (ql qr : TState m₁ m₂ m₃) :
    stepM isGT m₁ m₂ m₃ ql qr = .Y ∨ stepM isGT m₁ m₂ m₃ ql qr = .D := by
  cases ql <;> cases qr <;> simp [stepM]
  all_goals (split <;> simp)

theorem evalM_Y_or_D (isGT : Bool) (m₁ m₂ m₃ : Nat) (t : Tree (TSym m₁ m₂ m₃)) (p : Path) :
    evalM isGT m₁ m₂ m₃ t p = .Y ∨ evalM isGT m₁ m₂ m₃ t p = .D := by
  induction t generalizing p with
  | leaf _ => right; rfl
  | node x l r ihl ihr =>
    cases p with
    | here => exact stepM_Y_or_D isGT m₁ m₂ m₃ _ _
    | left p' => exact stepU_Y_or_D_left_Y_or_D isGT m₁ m₂ m₃ _ _ x (ihl p')
    | right p' => right; exact stepU_Y_or_D_right_eq_D isGT m₁ m₂ m₃ _ _ x (ihr p')

private theorem stepU_Y_or_D_eq_Y_iff (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) (hl : ql = .Y ∨ ql = .D) :
    stepU isGT m₁ m₂ m₃ ql qr x = .Y ↔ ql = .Y ∧ ∃ k : Fin m₃, qr = .C k ∧ isTgt k = true := by
  rcases hl with rfl | rfl
  · cases qr <;> simp [stepU]
  · cases qr <;> simp [stepU]

private theorem stepU_eq_Y_iff (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) :
    stepU isGT m₁ m₂ m₃ ql qr x = .Y ↔
      (ql = .L ∧ qr = .L ∧ x = .cY) ∨
      (ql = .Y ∧ ∃ k : Fin m₃, qr = .C k ∧ isTgt k = true) := by
  cases ql <;> cases qr <;> simp [stepU]
  all_goals first
    | (cases x <;> simp <;> (try split <;> simp))
    | (split <;> simp)

private theorem stepM_eq_Y_iff (isGT : Bool) (m₁ m₂ m₃ : Nat) (ql qr : TState m₁ m₂ m₃) :
    stepM isGT m₁ m₂ m₃ ql qr = .Y ↔
      (ql = .Z ∧ ∃ j : Fin m₂, qr = .B j ∧ isTgt j = true) ∨
      (isGT = true ∧ ql = .O ∧ ∃ k : Fin m₃, qr = .C k ∧ isTgt k = true) := by
  cases ql <;> cases qr <;> simp [stepM]

private theorem stepU_eq_Z_iff (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) :
    stepU isGT m₁ m₂ m₃ ql qr x = .Z ↔
      (ql = .L ∧ qr = .L ∧ x = .cZ) ∨
      (ql = .Z ∧ ∃ i : Fin m₁, qr = .A i ∧ isTgt i = true) := by
  cases ql <;> cases qr <;> simp [stepU]
  all_goals first
    | (cases x <;> simp <;> (try split <;> simp))
    | (split <;> simp)

private theorem stepU_eq_O_iff (isGT : Bool) (m₁ m₂ m₃ : Nat)
    (ql qr : TState m₁ m₂ m₃) (x : TSym m₁ m₂ m₃) :
    stepU isGT m₁ m₂ m₃ ql qr x = .O ↔
      isGT = true ∧ (
        (ql = .L ∧ qr = .L ∧ x = .cO) ∨
        (ql = .Z ∧ ∃ j : Fin m₂, qr = .B j ∧ isTgt j = true) ∨
        (ql = .O ∧ ∃ k : Fin m₃, qr = .C k ∧ isTgt k = true)) := by
  cases ql <;> cases qr <;> simp [stepU]
  all_goals first
    | (cases x <;> simp <;> (try split <;> simp))
    | (split <;> simp)

-- If evalU = Y, then NO single-mark query can evaluate to Y!
theorem evalU_Y_no_mark_Y (isGT : Bool) (m₁ m₂ m₃ : Nat) (t : Tree (TSym m₁ m₂ m₃))
    (hY : evalU isGT m₁ m₂ m₃ t = .Y) (p : Path) :
    evalM isGT m₁ m₂ m₃ t p ≠ .Y := by
  induction t generalizing p with
  | leaf _ => simp [evalU] at hY
  | node x l r ihl _ =>
    simp only [evalU, stepU_eq_Y_iff] at hY
    cases p with
    | here =>
      simp only [evalM, stepM_eq_Y_iff]
      rcases hY with ⟨hL, _, _⟩ | ⟨hYl, _⟩
      · rw [hL]; simp [stepM]
      · rw [hYl]; simp [stepM]
    | left p' =>
      simp only [evalM]
      intro hm
      have ⟨hMl, _⟩ := (stepU_Y_or_D_eq_Y_iff isGT m₁ m₂ m₃ _ _ x (evalM_Y_or_D isGT m₁ m₂ m₃ l p')).mp hm
      rcases hY with ⟨hL, _, _⟩ | ⟨hYl, _⟩
      · cases l with
        | leaf _ => simp [evalM] at hMl
        | node _ _ _ =>
          have := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ _).mp hL
          simp [Tree.shape] at this
      · exact ihl hYl p' hMl
    | right p' =>
      simp only [evalM]
      have hD := stepU_Y_or_D_right_eq_D isGT m₁ m₂ m₃ (evalU isGT m₁ m₂ m₃ l)
        (evalM isGT m₁ m₂ m₃ r p') x (evalM_Y_or_D isGT m₁ m₂ m₃ r p')
      rw [hD]; intro hc; cases hc

-- Helper: any evalM t p = Y must lie on the left spine (p = spinePath k for some k < leftDepth)
theorem evalM_eq_Y_on_spine (isGT : Bool) (m₁ m₂ m₃ : Nat) (t : Tree (TSym m₁ m₂ m₃)) (p : Path)
    (h : evalM isGT m₁ m₂ m₃ t p = .Y) :
    ∃ k < leftDepth t.shape, p = spinePath k := by
  induction t generalizing p with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases p with
    | here => exact ⟨0, by simp [Tree.shape, leftDepth], rfl⟩
    | left p' =>
      simp only [evalM] at h
      have ⟨hMl, _⟩ := (stepU_Y_or_D_eq_Y_iff isGT m₁ m₂ m₃ _ _ x (evalM_Y_or_D isGT m₁ m₂ m₃ l p')).mp h
      obtain ⟨k, hk, rfl⟩ := ihl p' hMl
      exact ⟨k + 1, by simp [Tree.shape, leftDepth]; omega, rfl⟩
    | right p' =>
      simp only [evalM] at h
      have hD := stepU_Y_or_D_right_eq_D isGT m₁ m₂ m₃ (evalU isGT m₁ m₂ m₃ l)
        (evalM isGT m₁ m₂ m₃ r p') x (evalM_Y_or_D isGT m₁ m₂ m₃ r p')
      rw [hD] at h; cases h

-- Exact right-sibling realization predicates for a fixed skeleton S:
def CanRealize (isGT : Bool) (m₁ m₂ m₃ : Nat) (s : Shape) (q : TState m₁ m₂ m₃) : Prop :=
  ∃ t : Tree (TSym m₁ m₂ m₃), t.shape = s ∧ evalU isGT m₁ m₂ m₃ t = q

def IsTargetA (m₁ m₂ m₃ : Nat) (hm1 : 2 ≤ m₁) (s : Shape) (isGT : Bool) : Prop :=
  CanRealize isGT m₁ m₂ m₃ s (.A (tgtFin hm1))

def IsTargetB (m₁ m₂ m₃ : Nat) (hm2 : 2 ≤ m₂) (s : Shape) (isGT : Bool) : Prop :=
  CanRealize isGT m₁ m₂ m₃ s (.B (tgtFin hm2))

def IsTargetC (m₁ m₂ m₃ : Nat) (hm3 : 2 ≤ m₃) (s : Shape) (isGT : Bool) : Prop :=
  CanRealize isGT m₁ m₂ m₃ s (.C (tgtFin hm3))

private theorem isTgt_eq_true_iff {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    isTgt i = true ↔ i = tgtFin hm := by
  simp only [isTgt, tgtFin, decide_eq_true_eq]
  constructor
  · intro h; apply Fin.ext; dsimp only; omega
  · intro h; rw [h]; dsimp only; omega

-- If evalU t = Z, then all right siblings strictly above the bottom (L,L) generate A(tgtFin)!
theorem evalU_Z_right_siblings {isGT : Bool} {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁)
    (t : Tree (TSym m₁ m₂ m₃)) (hZ : evalU isGT m₁ m₂ m₃ t = .Z)
    {k : Nat} {r : Shape} (hr : rightSiblingAt t.shape k = some r)
    (hlt : k + 1 < leftDepth t.shape) :
    IsTargetA m₁ m₂ m₃ hm1 r isGT := by
  induction t generalizing k with
  | leaf _ => simp [evalU] at hZ
  | node x l r' ihl _ =>
    simp only [evalU, stepU_eq_Z_iff] at hZ
    rcases hZ with ⟨hL, _, _⟩ | ⟨hZl, i, hAi, hti⟩
    · have hl_leaf : l.shape = .leaf := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l).mp hL
      simp [Tree.shape, leftDepth, hl_leaf] at hlt
    · cases k with
      | zero =>
        simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
        subst hr
        have hi : i = tgtFin hm1 := (isTgt_eq_true_iff hm1 i).mp hti
        subst hi
        exact ⟨r', rfl, hAi⟩
      | succ k' =>
        simp only [Tree.shape, rightSiblingAt] at hr
        simp only [Tree.shape, leftDepth] at hlt
        exact ihl hZl hr (by omega)

-- If evalU t = Y, then all right siblings above the bottom (L,L) generate C(tgtFin)!
theorem evalU_Y_right_siblings {isGT : Bool} {m₁ m₂ m₃ : Nat} (hm3 : 2 ≤ m₃)
    (t : Tree (TSym m₁ m₂ m₃)) (hY : evalU isGT m₁ m₂ m₃ t = .Y)
    {k : Nat} {r : Shape} (hr : rightSiblingAt t.shape k = some r)
    (hlt : k + 1 < leftDepth t.shape) :
    IsTargetC m₁ m₂ m₃ hm3 r isGT := by
  induction t generalizing k with
  | leaf _ => simp [evalU] at hY
  | node x l r' ihl _ =>
    simp only [evalU, stepU_eq_Y_iff] at hY
    rcases hY with ⟨hL, _, _⟩ | ⟨hYl, j, hCj, htj⟩
    · have hl_leaf : l.shape = .leaf := (evalU_eq_L_iff_leaf isGT m₁ m₂ m₃ l).mp hL
      simp [Tree.shape, leftDepth, hl_leaf] at hlt
    · cases k with
      | zero =>
        simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
        subst hr
        have hj : j = tgtFin hm3 := (isTgt_eq_true_iff hm3 j).mp htj
        subst hj
        exact ⟨r', rfl, hCj⟩
      | succ k' =>
        simp only [Tree.shape, rightSiblingAt] at hr
        simp only [Tree.shape, leftDepth] at hlt
        exact ihl hYl hr (by omega)

/-! ### Part 4A: A_EQ (isGT = false) exact table classification and <= 4 bound -/

theorem eq_evalM_eq_Y_props {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (t : Tree (TSym m₁ m₂ m₃)) (k : Nat)
    (h : evalM false m₁ m₂ m₃ t (spinePath k) = .Y) :
    k + 1 < leftDepth t.shape ∧
    evalU false m₁ m₂ m₃ t = .D ∧
    (∀ j < k, ∀ r, rightSiblingAt t.shape j = some r → IsTargetC m₁ m₂ m₃ hm3 r false) ∧
    (∀ r, rightSiblingAt t.shape k = some r → IsTargetB m₁ m₂ m₃ hm2 r false) ∧
    (∀ j, k < j → j + 1 < leftDepth t.shape → ∀ r, rightSiblingAt t.shape j = some r → IsTargetA m₁ m₂ m₃ hm1 r false) := by
  induction t generalizing k with
  | leaf _ => simp [evalM] at h
  | node x l r' ihl _ =>
    cases k with
    | zero =>
      simp only [spinePath, evalM, stepM_eq_Y_iff] at h
      rcases h with ⟨hZl, j, hBj, htj⟩ | ⟨hfalse, _⟩
      · have hj : j = tgtFin hm2 := (isTgt_eq_true_iff hm2 j).mp htj
        subst hj
        have hld : 1 ≤ leftDepth l.shape := by
          cases l with
          | leaf _ => simp [evalU] at hZl
          | node _ _ _ => simp [Tree.shape, leftDepth]
        refine ⟨by simp [Tree.shape, leftDepth]; omega, ?_, ?_, ?_, ?_⟩
        · simp [evalU, hZl, hBj, stepU]
        · intro j hj; omega
        · intro r hr
          simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
          subst hr; exact ⟨r', rfl, hBj⟩
        · intro j hgt hlt r hr
          cases j with
          | zero => omega
          | succ j' =>
            simp only [Tree.shape, rightSiblingAt] at hr
            simp only [Tree.shape, leftDepth] at hlt
            exact evalU_Z_right_siblings hm1 l hZl hr (by omega)
      · cases hfalse
    | succ k' =>
      simp only [spinePath, evalM] at h
      have ⟨hMl, c, hCc, htc⟩ := (stepU_Y_or_D_eq_Y_iff false m₁ m₂ m₃ _ _ x (evalM_Y_or_D false m₁ m₂ m₃ l (spinePath k'))).mp h
      have hc : c = tgtFin hm3 := (isTgt_eq_true_iff hm3 c).mp htc
      subst hc
      obtain ⟨hlt, hDl, hC, hB, hA⟩ := ihl k' hMl
      refine ⟨by simp [Tree.shape, leftDepth]; omega, ?_, ?_, ?_, ?_⟩
      · simp [evalU, hDl, stepU]
      · intro j hj r hr
        cases j with
        | zero =>
          simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
          subst hr; exact ⟨r', rfl, hCc⟩
        | succ j' =>
          simp only [Tree.shape, rightSiblingAt] at hr
          exact hC j' (by omega) r hr
      · intro r hr
        simp only [Tree.shape, rightSiblingAt] at hr
        exact hB r hr
      · intro j hgt hlt' r hr
        cases j with
        | zero => omega
        | succ j' =>
          simp only [Tree.shape, rightSiblingAt] at hr
          simp only [Tree.shape, leftDepth] at hlt'
          exact hA j' (by omega) (by omega) r hr

theorem eq_evalM_unique_Y {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (t : Tree (TSym m₁ m₂ m₃)) (p₁ p₂ : Path)
    (h1 : evalM false m₁ m₂ m₃ t p₁ = .Y) (h2 : evalM false m₁ m₂ m₃ t p₂ = .Y) :
    p₁ = p₂ := by
  obtain ⟨k₁, hk₁, rfl⟩ := evalM_eq_Y_on_spine false m₁ m₂ m₃ t p₁ h1
  obtain ⟨k₂, hk₂, rfl⟩ := evalM_eq_Y_on_spine false m₁ m₂ m₃ t p₂ h2
  clear hk₁ hk₂
  congr 1
  -- Show k₁ = k₂ by induction on t: if one is 0 and other is succ, l has both evalU = Z and evalU = D!
  induction t generalizing k₁ k₂ with
  | leaf _ => simp [evalM] at h1
  | node x l r ihl _ =>
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => rfl
      | succ k₂' =>
        simp only [spinePath, evalM, stepM_eq_Y_iff] at h1
        simp only [spinePath, evalM] at h2
        have ⟨hMl2, _⟩ := (stepU_Y_or_D_eq_Y_iff false m₁ m₂ m₃ _ _ x (evalM_Y_or_D false m₁ m₂ m₃ l (spinePath k₂'))).mp h2
        have hDl := (eq_evalM_eq_Y_props hm1 hm2 hm3 l k₂' hMl2).2.1
        rcases h1 with ⟨hZl, _⟩ | ⟨hf, _⟩
        · rw [hDl] at hZl; cases hZl
        · cases hf
    | succ k₁' =>
      cases k₂ with
      | zero =>
        simp only [spinePath, evalM, stepM_eq_Y_iff] at h2
        simp only [spinePath, evalM] at h1
        have ⟨hMl1, _⟩ := (stepU_Y_or_D_eq_Y_iff false m₁ m₂ m₃ _ _ x (evalM_Y_or_D false m₁ m₂ m₃ l (spinePath k₁'))).mp h1
        have hDl := (eq_evalM_eq_Y_props hm1 hm2 hm3 l k₁' hMl1).2.1
        rcases h2 with ⟨hZl, _⟩ | ⟨hf, _⟩
        · rw [hDl] at hZl; cases hZl
        · cases hf
      | succ k₂' =>
        simp only [spinePath, evalM] at h1 h2
        have hMl1 := ((stepU_Y_or_D_eq_Y_iff false m₁ m₂ m₃ _ _ x (evalM_Y_or_D false m₁ m₂ m₃ l (spinePath k₁'))).mp h1).1
        have hMl2 := ((stepU_Y_or_D_eq_Y_iff false m₁ m₂ m₃ _ _ x (evalM_Y_or_D false m₁ m₂ m₃ l (spinePath k₂'))).mp h2).1
        exact congrArg Nat.succ (ihl k₁' hMl1 k₂' hMl2)

-- Global O(log N) bound for A_EQ on EVERY skeleton S of ANY HS (proving kappa_lin(A_EQ) = infty)!
def eqGlobalTableList (S : Shape) : List (Option Path → Bool) :=
  allFalseTable :: onlyUnmarkedTable :: (List.range (leftDepth S)).map unitSpineTable

theorem eqGlobalTableList_length (S : Shape) :
    (eqGlobalTableList S).length = leftDepth S + 2 := by
  simp [eqGlobalTableList]

theorem eq_ansTable_in_global_list {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (S : Shape) (t : Tree (TSym m₁ m₂ m₃)) (hsh : t.shape = S) :
    ansTable false m₁ m₂ m₃ t ∈ eqGlobalTableList S := by
  by_cases hY : evalU false m₁ m₂ m₃ t = .Y
  · have htab : ansTable false m₁ m₂ m₃ t = onlyUnmarkedTable := by
      funext oq
      cases oq with
      | none => simp [ansTable, onlyUnmarkedTable, hY, outState]
      | some p =>
        simp only [ansTable, onlyUnmarkedTable]
        have hne := evalU_Y_no_mark_Y false m₁ m₂ m₃ t hY p
        cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
    rw [htab, eqGlobalTableList]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · by_cases hex : ∃ p, evalM false m₁ m₂ m₃ t p = .Y
    · rcases hex with ⟨p₀, hp₀⟩
      obtain ⟨k, hk, hpeq⟩ := evalM_eq_Y_on_spine false m₁ m₂ m₃ t p₀ hp₀
      have htab : ansTable false m₁ m₂ m₃ t = unitSpineTable k := by
        funext oq
        cases oq with
        | none =>
          simp only [ansTable, unitSpineTable]
          cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, unitSpineTable]
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro h1
            have hmy : evalM false m₁ m₂ m₃ t p = .Y := by
              cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
            exact (eq_evalM_unique_Y hm1 hm2 hm3 t p p₀ hmy hp₀).trans hpeq
          · intro he
            rw [he, ← hpeq, hp₀]; rfl
      rw [htab, eqGlobalTableList]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, ?_, rfl⟩))
      rw [← hsh]; exact List.mem_range.mpr hk
    · have htab : ansTable false m₁ m₂ m₃ t = allFalseTable := by
        funext oq
        cases oq with
        | none =>
          simp only [ansTable, allFalseTable]
          cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, allFalseTable]
          cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab, eqGlobalTableList]
      exact List.mem_cons_self

-- Helper: rightSiblingAt returns some whenever k < leftDepth
theorem rightSiblingAt_some_of_lt (S : Shape) (k : Nat) (hk : k < leftDepth S) :
    ∃ r, rightSiblingAt S k = some r := by
  induction S generalizing k with
  | leaf => simp [leftDepth] at hk
  | node l r ihl _ =>
    cases k with
    | zero => exact ⟨r, rfl⟩
    | succ k' =>
      simp only [leftDepth] at hk
      exact ihl k' (by omega)

-- Helper: a tri-ambiguous right sibling has HS >= m1*m2*m3
theorem tri_ambiguous_hs_ge {isGT : Bool} {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    {r : Shape}
    (hA : IsTargetA m₁ m₂ m₃ hm1 r isGT) (hB : IsTargetB m₁ m₂ m₃ hm2 r isGT) (hC : IsTargetC m₁ m₂ m₃ hm3 r isGT) :
    m₁ * m₂ * m₃ ≤ r.hs := by
  rcases hA with ⟨tA, hsA, eA⟩
  rcases hB with ⟨tB, hsB, eB⟩
  rcases hC with ⟨tC, hsC, eC⟩
  have h12' : tA.shape = tB.shape := hsA.trans hsB.symm
  have h13' : tA.shape = tC.shape := hsA.trans hsC.symm
  have h := (target_triple_hs_size_ge hm1 hm2 hm3 h12 h13 h23 tA tB tC h12' h13' eA eB eC).1
  rw [hsA] at h
  exact h

-- Classical existence of <= 4 tables list for A_EQ when HS(S) <= m1*m2*m3!
def EqValidK (m₁ m₂ m₃ : Nat) (S : Shape) (k : Nat) : Prop :=
  ∃ t : Tree (TSym m₁ m₂ m₃), t.shape = S ∧ evalM false m₁ m₂ m₃ t (spinePath k) = .Y

theorem eq_four_valid_k_impossible {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃)
    {k₁ k₂ k₃ k₄ : Nat} (h12lt : k₁ < k₂) (h23lt : k₂ < k₃) (h34lt : k₃ < k₄)
    (v1 : EqValidK m₁ m₂ m₃ S k₁) (v2 : EqValidK m₁ m₂ m₃ S k₂)
    (v3 : EqValidK m₁ m₂ m₃ S k₃) (v4 : EqValidK m₁ m₂ m₃ S k₄) : False := by
  rcases v1 with ⟨t1, hs1, e1⟩; rcases v2 with ⟨t2, hs2, e2⟩
  rcases v3 with ⟨t3, hs3, e3⟩; rcases v4 with ⟨t4, hs4, e4⟩
  have p1 := eq_evalM_eq_Y_props hm1 hm2 hm3 t1 k₁ e1
  have p2 := eq_evalM_eq_Y_props hm1 hm2 hm3 t2 k₂ e2
  have p3 := eq_evalM_eq_Y_props hm1 hm2 hm3 t3 k₃ e3
  have p4 := eq_evalM_eq_Y_props hm1 hm2 hm3 t4 k₄ e4
  rw [hs1] at p1; rw [hs2] at p2; rw [hs3] at p3; rw [hs4] at p4
  -- Both r_{k2} and r_{k3} are tri-ambiguous!
  -- Note: spine index 0 is TOP (root), larger index is LOWER!
  -- So k1 < k2 < k3 < k4 means k1 is HIGHER than k2, k2 is HIGHER than k3, k3 is HIGHER than k4!
  -- In p4: j < k4 => IsTargetC (so k2 and k3 are C!)
  -- In p1: k1 < j and j+1 < leftDepth => IsTargetA (so k2 and k3 are A!)
  -- In p2: k2 is B! In p3: k3 is B!
  obtain ⟨r2, hr2⟩ := rightSiblingAt_some_of_lt S k₂ (by omega)
  obtain ⟨r3, hr3⟩ := rightSiblingAt_some_of_lt S k₃ (by omega)
  have h2A : IsTargetA m₁ m₂ m₃ hm1 r2 false := p1.2.2.2.2 k₂ (by omega) (by omega) r2 hr2
  have h2B : IsTargetB m₁ m₂ m₃ hm2 r2 false := p2.2.2.2.1 r2 hr2
  have h2C : IsTargetC m₁ m₂ m₃ hm3 r2 false := p4.2.2.1 k₂ (by omega) r2 hr2
  have h3A : IsTargetA m₁ m₂ m₃ hm1 r3 false := p1.2.2.2.2 k₃ (by omega) (by omega) r3 hr3
  have h3B : IsTargetB m₁ m₂ m₃ hm2 r3 false := p3.2.2.2.1 r3 hr3
  have h3C : IsTargetC m₁ m₂ m₃ hm3 r3 false := p4.2.2.1 k₃ (by omega) r3 hr3
  have hhs2 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h2A h2B h2C
  have hhs3 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h3A h3B h3C
  have hgt := two_heavy_right_siblings_gt h23lt hr2 hr3 hhs2 hhs3
  omega

theorem eq_unmarked_and_three_valid_k_impossible {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃)
    (hY : CanRealize false m₁ m₂ m₃ S .Y)
    {k₁ k₂ k₃ : Nat} (h12lt : k₁ < k₂) (h23lt : k₂ < k₃)
    (v1 : EqValidK m₁ m₂ m₃ S k₁) (v2 : EqValidK m₁ m₂ m₃ S k₂)
    (v3 : EqValidK m₁ m₂ m₃ S k₃) : False := by
  rcases hY with ⟨tY, hsY, eY⟩
  rcases v1 with ⟨t1, hs1, e1⟩; rcases v2 with ⟨t2, hs2, e2⟩; rcases v3 with ⟨t3, hs3, e3⟩
  have p1 := eq_evalM_eq_Y_props hm1 hm2 hm3 t1 k₁ e1
  have p2 := eq_evalM_eq_Y_props hm1 hm2 hm3 t2 k₂ e2
  have p3 := eq_evalM_eq_Y_props hm1 hm2 hm3 t3 k₃ e3
  rw [hs1] at p1; rw [hs2] at p2; rw [hs3] at p3
  -- Both r_{k2} and r_{k3} are tri-ambiguous (C comes from tY!)
  obtain ⟨r2, hr2⟩ := rightSiblingAt_some_of_lt S k₂ (by omega)
  obtain ⟨r3, hr3⟩ := rightSiblingAt_some_of_lt S k₃ (by omega)
  have h2A : IsTargetA m₁ m₂ m₃ hm1 r2 false := p1.2.2.2.2 k₂ (by omega) (by omega) r2 hr2
  have h2B : IsTargetB m₁ m₂ m₃ hm2 r2 false := p2.2.2.2.1 r2 hr2
  have h2C : IsTargetC m₁ m₂ m₃ hm3 r2 false := by
    rw [← hsY] at hr2
    exact evalU_Y_right_siblings hm3 tY eY hr2 (by rw [hsY]; omega)
  have h3A : IsTargetA m₁ m₂ m₃ hm1 r3 false := p1.2.2.2.2 k₃ (by omega) (by omega) r3 hr3
  have h3B : IsTargetB m₁ m₂ m₃ hm2 r3 false := p3.2.2.2.1 r3 hr3
  have h3C : IsTargetC m₁ m₂ m₃ hm3 r3 false := by
    rw [← hsY] at hr3
    exact evalU_Y_right_siblings hm3 tY eY hr3 (by rw [hsY]; omega)
  have hhs2 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h2A h2B h2C
  have hhs3 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h3A h3B h3C
  have hgt := two_heavy_right_siblings_gt h23lt hr2 hr3 hhs2 hhs3
  omega

-- Helper: any predicate P on Nat with no strictly increasing (n+1)-tuple in [0, N)
-- is covered by a list of length <= n!
private theorem pairwise_take {α : Type} {R : α → α → Prop} (L : List α) (n : Nat)
    (hpw : L.Pairwise R) : (L.take n).Pairwise R := by
  induction L generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ n' =>
      simp only [List.take_succ_cons, List.pairwise_cons] at hpw ⊢
      exact ⟨fun b hb => hpw.1 b (List.mem_of_mem_take hb), ih n' hpw.2⟩

private theorem pred_bounded_list (P : Nat → Prop) (N n : Nat)
    (hno : ∀ L : List Nat, L.length = n + 1 → L.Pairwise (· < ·) → (∀ x ∈ L, x < N ∧ P x) → False) :
    ∃ L : List Nat, L.length ≤ n ∧ ∀ x, x < N → P x → x ∈ L := by
  classical
  -- Take the sorted list of all x < N with P x
  let S := (List.range N).filter (fun x => decide (P x))
  have hmem : ∀ x, x ∈ S ↔ x < N ∧ P x := by
    intro x
    simp [S, List.mem_filter, List.mem_range]
  have hpw : S.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hlen : S.length ≤ n := by
    by_cases hle : S.length ≤ n
    · exact hle
    · exfalso
      have hge : n + 1 ≤ S.length := by omega
      let sub := S.take (n + 1)
      have hsub_len : sub.length = n + 1 := by simp [sub, Nat.min_eq_left hge]
      have hsub_pw : sub.Pairwise (· < ·) := pairwise_take S (n + 1) hpw
      have hsub_mem : ∀ x ∈ sub, x < N ∧ P x := by
        intro x hx
        exact (hmem x).mp (List.mem_of_mem_take hx)
      exact hno sub hsub_len hsub_pw hsub_mem
  exact ⟨S, hlen, fun x hx hp => (hmem x).mpr ⟨hx, hp⟩⟩

theorem eq_hs_le_prod_at_most_4_tables {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃) :
    ∃ L : List (Option Path → Bool), L.length ≤ 4 ∧
      ∀ t : Tree (TSym m₁ m₂ m₃), t.shape = S → ansTable false m₁ m₂ m₃ t ∈ L := by
  classical
  by_cases hY : CanRealize false m₁ m₂ m₃ S .Y
  · -- At most 2 valid k's, plus allFalse and onlyUnmarked => <= 4!
    obtain ⟨Ks, hKlen, hKmem⟩ := pred_bounded_list (EqValidK m₁ m₂ m₃ S) (leftDepth S) 2 (by
      intro L hlen hpw hall
      match L, hlen with
      | [k₁, k₂, k₃], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
        exact eq_unmarked_and_three_valid_k_impossible hm1 hm2 hm3 h12 h13 h23 S hhs hY
          hpw.1.1 hpw.2.1 (hall k₁ (by simp)).2 (hall k₂ (by simp)).2 (hall k₃ (by simp)).2)
    refine ⟨allFalseTable :: onlyUnmarkedTable :: Ks.map unitSpineTable, by simp; omega, ?_⟩
    intro t ht
    by_cases hYu : evalU false m₁ m₂ m₃ t = .Y
    · have htab : ansTable false m₁ m₂ m₃ t = onlyUnmarkedTable := by
        funext oq; cases oq with
        | none => simp [ansTable, onlyUnmarkedTable, hYu, outState]
        | some p =>
          simp only [ansTable, onlyUnmarkedTable]
          have hne := evalU_Y_no_mark_Y false m₁ m₂ m₃ t hYu p
          cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases hex : ∃ p, evalM false m₁ m₂ m₃ t p = .Y
      · rcases hex with ⟨p₀, hp₀⟩
        obtain ⟨k, hk, hpeq⟩ := evalM_eq_Y_on_spine false m₁ m₂ m₃ t p₀ hp₀
        have htab : ansTable false m₁ m₂ m₃ t = unitSpineTable k := by
          funext oq; cases oq with
          | none =>
            simp only [ansTable, unitSpineTable]
            cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
          | some p =>
            simp only [ansTable, unitSpineTable]
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
            constructor
            · intro h1
              have hmy : evalM false m₁ m₂ m₃ t p = .Y := by
                cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
              exact (eq_evalM_unique_Y hm1 hm2 hm3 t p p₀ hmy hp₀).trans hpeq
            · intro he; rw [he, ← hpeq, hp₀]; rfl
        rw [htab]
        have hkS : k < leftDepth S := by rw [← ht]; exact hk
        have hvk : EqValidK m₁ m₂ m₃ S k := ⟨t, ht, by rw [← hpeq]; exact hp₀⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hKmem k hkS hvk, rfl⟩))
      · have htab : ansTable false m₁ m₂ m₃ t = allFalseTable := by
          funext oq; cases oq with
          | none =>
            simp only [ansTable, allFalseTable]
            cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
          | some p =>
            simp only [ansTable, allFalseTable]
            cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
        rw [htab]; exact List.mem_cons_self
  · -- onlyUnmarked is impossible! At most 3 valid k's + allFalse => <= 4!
    obtain ⟨Ks, hKlen, hKmem⟩ := pred_bounded_list (EqValidK m₁ m₂ m₃ S) (leftDepth S) 3 (by
      intro L hlen hpw hall
      match L, hlen with
      | [k₁, k₂, k₃, k₄], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
        exact eq_four_valid_k_impossible hm1 hm2 hm3 h12 h13 h23 S hhs
          hpw.1.1 hpw.2.1.1 hpw.2.2.1 (hall k₁ (by simp)).2 (hall k₂ (by simp)).2
          (hall k₃ (by simp)).2 (hall k₄ (by simp)).2)
    refine ⟨allFalseTable :: Ks.map unitSpineTable, by simp; omega, ?_⟩
    intro t ht
    have hYu : evalU false m₁ m₂ m₃ t ≠ .Y := fun h => hY ⟨t, ht, h⟩
    by_cases hex : ∃ p, evalM false m₁ m₂ m₃ t p = .Y
    · rcases hex with ⟨p₀, hp₀⟩
      obtain ⟨k, hk, hpeq⟩ := evalM_eq_Y_on_spine false m₁ m₂ m₃ t p₀ hp₀
      have htab : ansTable false m₁ m₂ m₃ t = unitSpineTable k := by
        funext oq; cases oq with
        | none =>
          simp only [ansTable, unitSpineTable]
          cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, unitSpineTable]
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          constructor
          · intro h1
            have hmy : evalM false m₁ m₂ m₃ t p = .Y := by
              cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
            exact (eq_evalM_unique_Y hm1 hm2 hm3 t p p₀ hmy hp₀).trans hpeq
          · intro he; rw [he, ← hpeq, hp₀]; rfl
      rw [htab]
      have hkS : k < leftDepth S := by rw [← ht]; exact hk
      have hvk : EqValidK m₁ m₂ m₃ S k := ⟨t, ht, by rw [← hpeq]; exact hp₀⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hKmem k hkS hvk, rfl⟩)
    · have htab : ansTable false m₁ m₂ m₃ t = allFalseTable := by
        funext oq; cases oq with
        | none =>
          simp only [ansTable, allFalseTable]
          cases hu : evalU false m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, allFalseTable]
          cases hm : evalM false m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab]; exact List.mem_cons_self

/-! ### Part 4B: A_GT (isGT = true) exact prefix-table classification,
    global <= leftDepth(S) + 2 bound, and <= 5 bound at HS <= m1*m2*m3 -/

theorem gt_evalM_eq_Y_evalU_O {m₁ m₂ m₃ : Nat} (t : Tree (TSym m₁ m₂ m₃)) (p : Path)
    (h : evalM true m₁ m₂ m₃ t p = .Y) : evalU true m₁ m₂ m₃ t = .O := by
  induction t generalizing p with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases p with
    | here =>
      simp only [evalM, stepM_eq_Y_iff] at h
      rcases h with ⟨hZl, j, hBj, htj⟩ | ⟨_, hOl, k, hCk, htk⟩
      · simp [evalU, hZl, hBj, htj, stepU]
      · simp [evalU, hOl, hCk, htk, stepU]
    | left p' =>
      simp only [evalM] at h
      have ⟨hMl, c, hCc, htc⟩ := (stepU_Y_or_D_eq_Y_iff true m₁ m₂ m₃ _ _ x (evalM_Y_or_D true m₁ m₂ m₃ l p')).mp h
      have hOl := ihl p' hMl
      simp [evalU, hOl, hCc, htc, stepU]
    | right p' =>
      simp only [evalM] at h
      have hD := stepU_Y_or_D_right_eq_D true m₁ m₂ m₃ (evalU true m₁ m₂ m₃ l)
        (evalM true m₁ m₂ m₃ r p') x (evalM_Y_or_D true m₁ m₂ m₃ r p')
      rw [hD] at h; cases h

theorem gt_evalM_downward {m₁ m₂ m₃ : Nat} (t : Tree (TSym m₁ m₂ m₃)) (k : Nat)
    (h : evalM true m₁ m₂ m₃ t (spinePath (k + 1)) = .Y) :
    evalM true m₁ m₂ m₃ t (spinePath k) = .Y := by
  induction t generalizing k with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    simp only [spinePath, evalM] at h
    have ⟨hMl, c, hCc, htc⟩ := (stepU_Y_or_D_eq_Y_iff true m₁ m₂ m₃ _ _ x (evalM_Y_or_D true m₁ m₂ m₃ l (spinePath k))).mp h
    cases k with
    | zero =>
      have hOl := gt_evalM_eq_Y_evalU_O l (spinePath 0) hMl
      simp [spinePath, evalM, hOl, hCc, htc, stepM]
    | succ k' =>
      have hprev := ihl k' hMl
      simp [spinePath, evalM, hprev, hCc, htc, stepU]

theorem gt_evalM_downward_le {m₁ m₂ m₃ : Nat} (t : Tree (TSym m₁ m₂ m₃)) {i k : Nat} (hle : i ≤ k)
    (h : evalM true m₁ m₂ m₃ t (spinePath k) = .Y) :
    evalM true m₁ m₂ m₃ t (spinePath i) = .Y := by
  suffices aux : ∀ d, evalM true m₁ m₂ m₃ t (spinePath (i + d)) = .Y →
      evalM true m₁ m₂ m₃ t (spinePath i) = .Y by
    have : i + (k - i) = k := by omega
    rw [← this] at h
    exact aux (k - i) h
  intro d
  induction d with
  | zero => intro hh; exact hh
  | succ d ih => intro hh; exact ih (gt_evalM_downward t (i + d) hh)

private theorem range_any_spine_iff (k : Nat) (p : Path) :
    (List.range (k + 1)).any (fun i => p == spinePath i) = true ↔
      ∃ i ≤ k, p = spinePath i := by
  constructor
  · intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨i, hi, heq⟩
    simp only [List.mem_range] at hi
    simp only [beq_iff_eq] at heq
    exact ⟨i, by omega, heq⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.any_eq_true]
    exact ⟨i, List.mem_range.mpr (by omega), by simp⟩

private theorem exists_max_nat (P : Nat → Prop) (bound : Nat) :
    (∀ k, P k → k ≤ bound) → (∃ k, P k) →
    ∃ k₀, k₀ ≤ bound ∧ P k₀ ∧ ∀ k, P k → k ≤ k₀ := by
  classical
  induction bound with
  | zero =>
    intro hbd hex
    rcases hex with ⟨k, hk⟩
    have hk0 : k = 0 := by have := hbd k hk; omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hk, hbd⟩
  | succ b ih =>
    intro hbd hex
    by_cases htop : P (b + 1)
    · exact ⟨b + 1, Nat.le_refl _, htop, hbd⟩
    · have hbd' : ∀ k, P k → k ≤ b := by
        intro k hk
        have hle := hbd k hk
        by_cases he : k = b + 1
        · subst he; exact False.elim (htop hk)
        · omega
      obtain ⟨k₀, hk₀, hp, hmax⟩ := ih hbd' hex
      exact ⟨k₀, by omega, hp, hmax⟩

-- Global O(log N) bound for A_GT on EVERY skeleton S of ANY HS (proving kappa_lin(A_GT) = infty)!
def gtGlobalTableList (S : Shape) : List (Option Path → Bool) :=
  allFalseTable :: onlyUnmarkedTable :: (List.range (leftDepth S)).map prefixSpineTable

theorem gtGlobalTableList_length (S : Shape) :
    (gtGlobalTableList S).length = leftDepth S + 2 := by
  simp [gtGlobalTableList]

theorem gt_ansTable_in_global_list {m₁ m₂ m₃ : Nat}
    (S : Shape) (t : Tree (TSym m₁ m₂ m₃)) (hsh : t.shape = S) :
    ansTable true m₁ m₂ m₃ t ∈ gtGlobalTableList S := by
  by_cases hY : evalU true m₁ m₂ m₃ t = .Y
  · have htab : ansTable true m₁ m₂ m₃ t = onlyUnmarkedTable := by
      funext oq; cases oq with
      | none => simp [ansTable, onlyUnmarkedTable, hY, outState]
      | some p =>
        simp only [ansTable, onlyUnmarkedTable]
        have hne := evalU_Y_no_mark_Y true m₁ m₂ m₃ t hY p
        cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
    rw [htab, gtGlobalTableList]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · by_cases hex : ∃ p, evalM true m₁ m₂ m₃ t p = .Y
    · have hexk : ∃ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y := by
        rcases hex with ⟨p, hp⟩
        obtain ⟨k, _, rfl⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t p hp
        exact ⟨k, hp⟩
      have hbd : ∀ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y → k ≤ leftDepth t.shape := by
        intro k hk
        obtain ⟨k', hk', hpeq⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t (spinePath k) hk
        have heq := spinePath_inj hpeq
        omega
      obtain ⟨k₀, _, hk₀Y, hmax⟩ := exists_max_nat (fun k => evalM true m₁ m₂ m₃ t (spinePath k) = .Y)
        (leftDepth t.shape) hbd hexk
      obtain ⟨k₀', hk₀lt, hpeq⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t (spinePath k₀) hk₀Y
      have heq0 : k₀ = k₀' := spinePath_inj hpeq
      subst heq0
      have htab : ansTable true m₁ m₂ m₃ t = prefixSpineTable k₀ := by
        funext oq; cases oq with
        | none =>
          simp only [ansTable, prefixSpineTable]
          cases hu : evalU true m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, prefixSpineTable]
          apply Bool.eq_iff_iff.mpr
          rw [range_any_spine_iff]
          constructor
          · intro h1
            have hmy : evalM true m₁ m₂ m₃ t p = .Y := by
              cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
            obtain ⟨i, _, rfl⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t p hmy
            exact ⟨i, hmax i hmy, rfl⟩
          · rintro ⟨i, hle, rfl⟩
            have hmi := gt_evalM_downward_le t hle hk₀Y
            simp [hmi, outState]
      rw [htab, gtGlobalTableList]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k₀, ?_, rfl⟩))
      rw [← hsh]; exact List.mem_range.mpr hk₀lt
    · have htab : ansTable true m₁ m₂ m₃ t = allFalseTable := by
        funext oq; cases oq with
        | none =>
          simp only [ansTable, allFalseTable]
          cases hu : evalU true m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, allFalseTable]
          cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab, gtGlobalTableList]
      exact List.mem_cons_self

-- Helper: if evalU true t = .O and 2 <= leftDepth t.shape, then evalM true t .here = .Y!
private theorem gt_evalU_O_marks_root {m₁ m₂ m₃ : Nat} (t : Tree (TSym m₁ m₂ m₃))
    (hO : evalU true m₁ m₂ m₃ t = .O) (hld : 2 ≤ leftDepth t.shape) :
    evalM true m₁ m₂ m₃ t .here = .Y := by
  cases t with
  | leaf _ => simp [Tree.shape, leftDepth] at hld
  | node x l r =>
    simp only [evalU, stepU_eq_O_iff] at hO
    rcases hO.2 with ⟨hL, _, _⟩ | ⟨hZl, j, hBj, htj⟩ | ⟨hOl, c, hCc, htc⟩
    · have hl_leaf : l.shape = .leaf := (evalU_eq_L_iff_leaf true m₁ m₂ m₃ l).mp hL
      simp [Tree.shape, leftDepth, hl_leaf] at hld
    · simp [evalM, stepM, hZl, hBj, htj]
    · simp [evalM, stepM, hOl, hCc, htc]

-- Structural analysis of a MAXIMAL spine mark k₀ in A_GT with k₀ + 2 < leftDepth:
-- At k₀, the left child has leftDepth >= 2, so it CANNOT have evalU = O (else k₀ + 1 would also mark Y!).
-- Hence k₀ MUST use (Z, B(tgtFin)), yielding C above k₀, B at k₀, and A strictly below k₀!
theorem gt_max_mark_props {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (t : Tree (TSym m₁ m₂ m₃)) (k₀ : Nat)
    (hY : evalM true m₁ m₂ m₃ t (spinePath k₀) = .Y)
    (hmax : ∀ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y → k ≤ k₀)
    (hstrict : k₀ + 2 < leftDepth t.shape) :
    (∀ j < k₀, ∀ r, rightSiblingAt t.shape j = some r → IsTargetC m₁ m₂ m₃ hm3 r true) ∧
    (∀ r, rightSiblingAt t.shape k₀ = some r → IsTargetB m₁ m₂ m₃ hm2 r true) ∧
    (∀ j, k₀ < j → j + 1 < leftDepth t.shape → ∀ r, rightSiblingAt t.shape j = some r → IsTargetA m₁ m₂ m₃ hm1 r true) := by
  induction t generalizing k₀ with
  | leaf _ => simp [evalM] at hY
  | node x l r' ihl _ =>
    cases k₀ with
    | zero =>
      simp only [spinePath, evalM, stepM_eq_Y_iff] at hY
      rcases hY with ⟨hZl, j, hBj, htj⟩ | ⟨_, hOl, c, hCc, htc⟩
      · have hj : j = tgtFin hm2 := (isTgt_eq_true_iff hm2 j).mp htj
        subst hj
        refine ⟨by intro j hj; omega, ?_, ?_⟩
        · intro r hr
          simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
          subst hr; exact ⟨r', rfl, hBj⟩
        · intro j hgt hlt r hr
          cases j with
          | zero => omega
          | succ j' =>
            simp only [Tree.shape, rightSiblingAt] at hr
            simp only [Tree.shape, leftDepth] at hlt
            exact evalU_Z_right_siblings hm1 l hZl hr (by omega)
      · -- l has leftDepth >= 2 and evalU l = O => evalM l .here = Y => evalM (node x l r') (spinePath 1) = Y!
        simp only [Tree.shape, leftDepth] at hstrict
        have hMl : evalM true m₁ m₂ m₃ l .here = .Y := gt_evalU_O_marks_root l hOl (by omega)
        have h1 : evalM true m₁ m₂ m₃ (.node x l r') (spinePath 1) = .Y := by
          simp [spinePath, evalM, hMl, hCc, htc, stepU]
        have hle := hmax 1 h1
        omega
    | succ k₀' =>
      simp only [spinePath, evalM] at hY
      have ⟨hMl, c, hCc, htc⟩ := (stepU_Y_or_D_eq_Y_iff true m₁ m₂ m₃ _ _ x (evalM_Y_or_D true m₁ m₂ m₃ l (spinePath k₀'))).mp hY
      have hc : c = tgtFin hm3 := (isTgt_eq_true_iff hm3 c).mp htc
      subst hc
      have hmax' : ∀ k, evalM true m₁ m₂ m₃ l (spinePath k) = .Y → k ≤ k₀' := by
        intro k hk
        have hk1 : evalM true m₁ m₂ m₃ (.node x l r') (spinePath (k + 1)) = .Y := by
          simp [spinePath, evalM, hk, hCc, htc, stepU]
        have := hmax (k + 1) hk1
        omega
      simp only [Tree.shape, leftDepth] at hstrict
      obtain ⟨hC, hB, hA⟩ := ihl k₀' hMl hmax' (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro j hj r hr
        cases j with
        | zero =>
          simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at hr
          subst hr; exact ⟨r', rfl, hCc⟩
        | succ j' =>
          simp only [Tree.shape, rightSiblingAt] at hr
          exact hC j' (by omega) r hr
      · intro r hr
        simp only [Tree.shape, rightSiblingAt] at hr
        exact hB r hr
      · intro j hgt hlt' r hr
        cases j with
        | zero => omega
        | succ j' =>
          simp only [Tree.shape, rightSiblingAt] at hr
          simp only [Tree.shape, leftDepth] at hlt'
          exact hA j' (by omega) (by omega) r hr

def GtStrictMaxK (m₁ m₂ m₃ : Nat) (S : Shape) (k₀ : Nat) : Prop :=
  ∃ t : Tree (TSym m₁ m₂ m₃), t.shape = S ∧
    evalM true m₁ m₂ m₃ t (spinePath k₀) = .Y ∧
    (∀ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y → k ≤ k₀)

theorem gt_four_strict_max_impossible {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃)
    {k₁ k₂ k₃ k₄ : Nat} (h12lt : k₁ < k₂) (h23lt : k₂ < k₃) (h34lt : k₃ < k₄)
    (h4lt : k₄ + 2 < leftDepth S)
    (v1 : GtStrictMaxK m₁ m₂ m₃ S k₁) (v2 : GtStrictMaxK m₁ m₂ m₃ S k₂)
    (v3 : GtStrictMaxK m₁ m₂ m₃ S k₃) (v4 : GtStrictMaxK m₁ m₂ m₃ S k₄) : False := by
  rcases v1 with ⟨t1, hs1, e1, m1⟩; rcases v2 with ⟨t2, hs2, e2, m2⟩
  rcases v3 with ⟨t3, hs3, e3, m3⟩; rcases v4 with ⟨t4, hs4, e4, m4⟩
  have p1 := gt_max_mark_props hm1 hm2 hm3 t1 k₁ e1 m1 (by rw [hs1]; omega)
  have p2 := gt_max_mark_props hm1 hm2 hm3 t2 k₂ e2 m2 (by rw [hs2]; omega)
  have p3 := gt_max_mark_props hm1 hm2 hm3 t3 k₃ e3 m3 (by rw [hs3]; omega)
  have p4 := gt_max_mark_props hm1 hm2 hm3 t4 k₄ e4 m4 (by rw [hs4]; omega)
  rw [hs1] at p1; rw [hs2] at p2; rw [hs3] at p3; rw [hs4] at p4
  obtain ⟨r2, hr2⟩ := rightSiblingAt_some_of_lt S k₂ (by omega)
  obtain ⟨r3, hr3⟩ := rightSiblingAt_some_of_lt S k₃ (by omega)
  have h2A : IsTargetA m₁ m₂ m₃ hm1 r2 true := p1.2.2 k₂ (by omega) (by omega) r2 hr2
  have h2B : IsTargetB m₁ m₂ m₃ hm2 r2 true := p2.2.1 r2 hr2
  have h2C : IsTargetC m₁ m₂ m₃ hm3 r2 true := p4.1 k₂ (by omega) r2 hr2
  have h3A : IsTargetA m₁ m₂ m₃ hm1 r3 true := p1.2.2 k₃ (by omega) (by omega) r3 hr3
  have h3B : IsTargetB m₁ m₂ m₃ hm2 r3 true := p3.2.1 r3 hr3
  have h3C : IsTargetC m₁ m₂ m₃ hm3 r3 true := p4.1 k₃ (by omega) r3 hr3
  have hhs2 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h2A h2B h2C
  have hhs3 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h3A h3B h3C
  have hgt := two_heavy_right_siblings_gt h23lt hr2 hr3 hhs2 hhs3
  omega

theorem gt_unmarked_and_three_strict_max_impossible {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃)
    (hY : CanRealize true m₁ m₂ m₃ S .Y)
    {k₁ k₂ k₃ : Nat} (h12lt : k₁ < k₂) (h23lt : k₂ < k₃)
    (h3lt : k₃ + 2 < leftDepth S)
    (v1 : GtStrictMaxK m₁ m₂ m₃ S k₁) (v2 : GtStrictMaxK m₁ m₂ m₃ S k₂)
    (v3 : GtStrictMaxK m₁ m₂ m₃ S k₃) : False := by
  rcases hY with ⟨tY, hsY, eY⟩
  rcases v1 with ⟨t1, hs1, e1, m1⟩; rcases v2 with ⟨t2, hs2, e2, m2⟩
  rcases v3 with ⟨t3, hs3, e3, m3⟩
  have p1 := gt_max_mark_props hm1 hm2 hm3 t1 k₁ e1 m1 (by rw [hs1]; omega)
  have p2 := gt_max_mark_props hm1 hm2 hm3 t2 k₂ e2 m2 (by rw [hs2]; omega)
  have p3 := gt_max_mark_props hm1 hm2 hm3 t3 k₃ e3 m3 (by rw [hs3]; omega)
  rw [hs1] at p1; rw [hs2] at p2; rw [hs3] at p3
  obtain ⟨r2, hr2⟩ := rightSiblingAt_some_of_lt S k₂ (by omega)
  obtain ⟨r3, hr3⟩ := rightSiblingAt_some_of_lt S k₃ (by omega)
  have h2A : IsTargetA m₁ m₂ m₃ hm1 r2 true := p1.2.2 k₂ (by omega) (by omega) r2 hr2
  have h2B : IsTargetB m₁ m₂ m₃ hm2 r2 true := p2.2.1 r2 hr2
  have h2C : IsTargetC m₁ m₂ m₃ hm3 r2 true := by
    rw [← hsY] at hr2
    exact evalU_Y_right_siblings hm3 tY eY hr2 (by rw [hsY]; omega)
  have h3A : IsTargetA m₁ m₂ m₃ hm1 r3 true := p1.2.2 k₃ (by omega) (by omega) r3 hr3
  have h3B : IsTargetB m₁ m₂ m₃ hm2 r3 true := p3.2.1 r3 hr3
  have h3C : IsTargetC m₁ m₂ m₃ hm3 r3 true := by
    rw [← hsY] at hr3
    exact evalU_Y_right_siblings hm3 tY eY hr3 (by rw [hsY]; omega)
  have hhs2 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h2A h2B h2C
  have hhs3 := tri_ambiguous_hs_ge hm1 hm2 hm3 h12 h13 h23 h3A h3B h3C
  have hgt := two_heavy_right_siblings_gt h23lt hr2 hr3 hhs2 hhs3
  omega

-- Helper: any evalM true t (spinePath k) = Y implies k + 1 < leftDepth t.shape
private theorem gt_evalM_eq_Y_lt_pred {m₁ m₂ m₃ : Nat} (t : Tree (TSym m₁ m₂ m₃)) (k : Nat)
    (h : evalM true m₁ m₂ m₃ t (spinePath k) = .Y) : k + 1 < leftDepth t.shape := by
  induction t generalizing k with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases k with
    | zero =>
      simp only [spinePath, evalM, stepM_eq_Y_iff] at h
      have hld : 1 ≤ leftDepth l.shape := by
        cases l with
        | leaf _ =>
          rcases h with ⟨hZl, _⟩ | ⟨_, hOl, _⟩
          · simp [evalU] at hZl
          · simp [evalU] at hOl
        | node _ _ _ => simp [Tree.shape, leftDepth]
      simp [Tree.shape, leftDepth]; omega
    | succ k' =>
      simp only [spinePath, evalM] at h
      have ⟨hMl, _⟩ := (stepU_Y_or_D_eq_Y_iff true m₁ m₂ m₃ _ _ x (evalM_Y_or_D true m₁ m₂ m₃ l (spinePath k'))).mp h
      have := ihl k' hMl
      simp [Tree.shape, leftDepth]; omega

theorem gt_hs_le_prod_at_most_5_tables {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (h12 : Coprime m₁ m₂) (h13 : Coprime m₁ m₃) (h23 : Coprime m₂ m₃)
    (S : Shape) (hhs : S.hs ≤ m₁ * m₂ * m₃) :
    ∃ L : List (Option Path → Bool), L.length ≤ 5 ∧
      ∀ t : Tree (TSym m₁ m₂ m₃), t.shape = S → ansTable true m₁ m₂ m₃ t ∈ L := by
  classical
  -- Helper: extract prefixSpineTable k₀ characterization for any tree t with evalU != Y and some evalM = Y
  have hclass : ∀ t : Tree (TSym m₁ m₂ m₃), t.shape = S → evalU true m₁ m₂ m₃ t ≠ .Y →
      (∃ p, evalM true m₁ m₂ m₃ t p = .Y) →
      ∃ k₀, k₀ + 1 < leftDepth S ∧ GtStrictMaxK m₁ m₂ m₃ S k₀ ∧
        ansTable true m₁ m₂ m₃ t = prefixSpineTable k₀ := by
    intro t ht hYu hex
    have hexk : ∃ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y := by
      rcases hex with ⟨p, hp⟩
      obtain ⟨k, _, rfl⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t p hp
      exact ⟨k, hp⟩
    have hbd : ∀ k, evalM true m₁ m₂ m₃ t (spinePath k) = .Y → k ≤ leftDepth t.shape := by
      intro k hk
      have := gt_evalM_eq_Y_lt_pred t k hk; omega
    obtain ⟨k₀, _, hk₀Y, hmax⟩ := exists_max_nat (fun k => evalM true m₁ m₂ m₃ t (spinePath k) = .Y)
      (leftDepth t.shape) hbd hexk
    have hlt := gt_evalM_eq_Y_lt_pred t k₀ hk₀Y
    have htab : ansTable true m₁ m₂ m₃ t = prefixSpineTable k₀ := by
      funext oq; cases oq with
      | none =>
        simp only [ansTable, prefixSpineTable]
        cases hu : evalU true m₁ m₂ m₃ t <;> simp_all [outState]
      | some p =>
        simp only [ansTable, prefixSpineTable]
        apply Bool.eq_iff_iff.mpr; rw [range_any_spine_iff]
        constructor
        · intro h1
          have hmy : evalM true m₁ m₂ m₃ t p = .Y := by
            cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
          obtain ⟨i, _, rfl⟩ := evalM_eq_Y_on_spine true m₁ m₂ m₃ t p hmy
          exact ⟨i, hmax i hmy, rfl⟩
        · rintro ⟨i, hle, rfl⟩
          have hmi := gt_evalM_downward_le t hle hk₀Y
          simp [hmi, outState]
    exact ⟨k₀, by rw [← ht]; exact hlt, ⟨t, ht, hk₀Y, hmax⟩, htab⟩

  by_cases hY : CanRealize true m₁ m₂ m₃ S .Y
  · -- At most 2 strict k₀ < leftDepth S - 2, plus allFalse, onlyUnmarked, prefix(leftDepth S - 2) => <= 5!
    obtain ⟨Ks, hKlen, hKmem⟩ := pred_bounded_list (GtStrictMaxK m₁ m₂ m₃ S) (leftDepth S - 2) 2 (by
      intro L hlen hpw hall
      match L, hlen with
      | [k₁, k₂, k₃], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
        have h3 := (hall k₃ (by simp)).1
        exact gt_unmarked_and_three_strict_max_impossible hm1 hm2 hm3 h12 h13 h23 S hhs hY
          hpw.1.1 hpw.2.1 (by omega) (hall k₁ (by simp)).2 (hall k₂ (by simp)).2 (hall k₃ (by simp)).2)
    refine ⟨allFalseTable :: onlyUnmarkedTable :: prefixSpineTable (leftDepth S - 2) ::
      Ks.map prefixSpineTable, by simp; omega, ?_⟩
    intro t ht
    by_cases hYu : evalU true m₁ m₂ m₃ t = .Y
    · have htab : ansTable true m₁ m₂ m₃ t = onlyUnmarkedTable := by
        funext oq; cases oq with
        | none => simp [ansTable, onlyUnmarkedTable, hYu, outState]
        | some p =>
          simp only [ansTable, onlyUnmarkedTable]
          have hne := evalU_Y_no_mark_Y true m₁ m₂ m₃ t hYu p
          cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases hex : ∃ p, evalM true m₁ m₂ m₃ t p = .Y
      · obtain ⟨k₀, hlt, hv, htab⟩ := hclass t ht hYu hex
        rw [htab]
        by_cases htop : k₀ = leftDepth S - 2
        · rw [htop]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have hlt2 : k₀ < leftDepth S - 2 := by omega
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨k₀, hKmem k₀ hlt2 hv, rfl⟩)))
      · have htab : ansTable true m₁ m₂ m₃ t = allFalseTable := by
          funext oq; cases oq with
          | none =>
            simp only [ansTable, allFalseTable]
            cases hu : evalU true m₁ m₂ m₃ t <;> simp_all [outState]
          | some p =>
            simp only [ansTable, allFalseTable]
            cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
        rw [htab]; exact List.mem_cons_self
  · -- onlyUnmarked impossible! At most 3 strict k₀ < leftDepth S - 2, plus allFalse & prefix(leftDepth S - 2) => <= 5!
    obtain ⟨Ks, hKlen, hKmem⟩ := pred_bounded_list (GtStrictMaxK m₁ m₂ m₃ S) (leftDepth S - 2) 3 (by
      intro L hlen hpw hall
      match L, hlen with
      | [k₁, k₂, k₃, k₄], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
        have h4 := (hall k₄ (by simp)).1
        exact gt_four_strict_max_impossible hm1 hm2 hm3 h12 h13 h23 S hhs
          hpw.1.1 hpw.2.1.1 hpw.2.2.1 (by omega)
          (hall k₁ (by simp)).2 (hall k₂ (by simp)).2 (hall k₃ (by simp)).2 (hall k₄ (by simp)).2)
    refine ⟨allFalseTable :: prefixSpineTable (leftDepth S - 2) :: Ks.map prefixSpineTable, by simp; omega, ?_⟩
    intro t ht
    have hYu : evalU true m₁ m₂ m₃ t ≠ .Y := fun h => hY ⟨t, ht, h⟩
    by_cases hex : ∃ p, evalM true m₁ m₂ m₃ t p = .Y
    · obtain ⟨k₀, hlt, hv, htab⟩ := hclass t ht hYu hex
      rw [htab]
      by_cases htop : k₀ = leftDepth S - 2
      · rw [htop]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · have hlt2 : k₀ < leftDepth S - 2 := by omega
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨k₀, hKmem k₀ hlt2 hv, rfl⟩))
    · have htab : ansTable true m₁ m₂ m₃ t = allFalseTable := by
        funext oq; cases oq with
        | none =>
          simp only [ansTable, allFalseTable]
          cases hu : evalU true m₁ m₂ m₃ t <;> simp_all [outState]
        | some p =>
          simp only [ansTable, allFalseTable]
          cases hm : evalM true m₁ m₂ m₃ t p <;> simp_all [outState]
      rw [htab]; exact List.mem_cons_self

/-! ## Part 5: HS <= m1*m2*m3 + 1 constructions (EQ log family & GT matrix) -/

def treeZ {m₁ m₂ m₃ : Nat} : Tree (TSym m₁ m₂ m₃) := .node .cZ leafD leafD

def buildSpine {m₁ m₂ m₃ : Nat} (base : Tree (TSym m₁ m₂ m₃)) :
    List (Tree (TSym m₁ m₂ m₃)) → Tree (TSym m₁ m₂ m₃)
  | [] => base
  | r :: rs => .node .cD (buildSpine base rs) r

theorem buildSpine_shape {m₁ m₂ m₃ : Nat} (base : Tree (TSym m₁ m₂ m₃))
    (rs₁ rs₂ : List (Tree (TSym m₁ m₂ m₃)))
    (hlen : rs₁.length = rs₂.length)
    (hsh : ∀ i (h1 : i < rs₁.length) (h2 : i < rs₂.length), (rs₁[i]).shape = (rs₂[i]).shape) :
    (buildSpine base rs₁).shape = (buildSpine base rs₂).shape := by
  induction rs₁ generalizing rs₂ with
  | nil =>
    cases rs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases rs₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [buildSpine, Tree.shape, Shape.node.injEq]
      constructor
      · exact ih bs (by simp at hlen; exact hlen) (fun i h1 h2 => hsh (i + 1) (by simp; omega) (by simp; omega))
      · exact hsh 0 (by simp) (by simp)

theorem buildSpine_hs_le {m₁ m₂ m₃ : Nat} (base : Tree (TSym m₁ m₂ m₃))
    (rs : List (Tree (TSym m₁ m₂ m₃))) (K : Nat)
    (hb : base.shape.hs ≤ K + 1) (hr : ∀ r ∈ rs, r.shape.hs ≤ K) :
    (buildSpine base rs).shape.hs ≤ K + 1 := by
  induction rs with
  | nil => exact hb
  | cons a as ih =>
    simp only [buildSpine, Tree.shape, Shape.hs]
    have hl := ih (fun r h => hr r (List.mem_cons_of_mem a h))
    have ha := hr a List.mem_cons_self
    have hstep := hsStep_le_max_succ (buildSpine base as).shape.hs a.shape.hs
    omega

theorem buildSpine_size {m₁ m₂ m₃ : Nat} (base : Tree (TSym m₁ m₂ m₃))
    (rs : List (Tree (TSym m₁ m₂ m₃))) (sz : Nat)
    (hr : ∀ r ∈ rs, r.shape.size = sz) :
    (buildSpine base rs).shape.size = base.shape.size + rs.length * (sz + 1) := by
  induction rs with
  | nil => simp [buildSpine]
  | cons a as ih =>
    simp only [buildSpine, Tree.shape, Shape.size, List.length_cons]
    have hl := ih (fun r h => hr r (List.mem_cons_of_mem a h))
    have ha := hr a List.mem_cons_self
    rw [hl, ha, Nat.succ_mul]
    omega

-- Build the family of m + 1 trees (indexed by r in 0..m, where index 0 = top-to-bottom):
-- For r < m: r copies of tC on top, then 1 copy of tB, then (m - 1 - r) copies of tA on bottom!
-- For r = m: m copies of tA!
def familyList {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) : List (Tree (TSym m₁ m₂ m₃)) :=
  let P := m₁ * m₂ * m₃
  let tA := perfectTreeA m₁ m₂ m₃ hm1 P
  let tB := perfectTreeB m₁ m₂ m₃ hm2 P
  let tC := perfectTreeC m₁ m₂ m₃ hm3 P
  if r < m then
    List.replicate r tC ++ [tB] ++ List.replicate (m - 1 - r) tA
  else
    List.replicate m tA

def familyTree {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) : Tree (TSym m₁ m₂ m₃) :=
  buildSpine treeZ (familyList hm1 hm2 hm3 m r)

theorem familyList_length {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) : (familyList hm1 hm2 hm3 m r).length = m := by
  unfold familyList
  split <;> simp <;> omega

theorem familyList_all_perfect {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) : ∀ t ∈ familyList hm1 hm2 hm3 m r, t.shape = perfectShape (m₁ * m₂ * m₃) := by
  unfold familyList
  split
  · intro t ht
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ht
    rcases ht with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact perfectTreeC_shape _ _ _ hm3 _
    · exact perfectTreeB_shape _ _ _ hm2 _
    · exact perfectTreeA_shape _ _ _ hm1 _
  · intro t ht
    simp only [List.mem_replicate] at ht
    rcases ht with ⟨_, rfl⟩
    exact perfectTreeA_shape _ _ _ hm1 _

theorem familyTree_same_shape {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r₁ r₂ : Nat) :
    (familyTree hm1 hm2 hm3 m r₁).shape = (familyTree hm1 hm2 hm3 m r₂).shape := by
  apply buildSpine_shape
  · rw [familyList_length, familyList_length]
  · intro i h1 h2
    have ha := familyList_all_perfect hm1 hm2 hm3 m r₁ _ (List.getElem_mem h1)
    have hb := familyList_all_perfect hm1 hm2 hm3 m r₂ _ (List.getElem_mem h2)
    rw [ha, hb]

theorem familyTree_hs_le {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) :
    (familyTree hm1 hm2 hm3 m r).shape.hs ≤ m₁ * m₂ * m₃ + 1 := by
  apply buildSpine_hs_le
  · have hP : 1 ≤ m₁ * m₂ * m₃ := by
      have : 4 ≤ m₁ * m₂ := Nat.mul_le_mul hm1 hm2
      have : 8 ≤ m₁ * m₂ * m₃ := Nat.mul_le_mul this hm3
      omega
    change 1 ≤ m₁ * m₂ * m₃ + 1; omega
  · intro t ht
    rw [familyList_all_perfect hm1 hm2 hm3 m r t ht, perfectShape_hs]
    exact Nat.le_refl _

theorem familyTree_size {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r : Nat) :
    (familyTree hm1 hm2 hm3 m r).shape.size = 3 + m * 2 ^ (m₁ * m₂ * m₃ + 1) := by
  have hsz := buildSpine_size treeZ (familyList hm1 hm2 hm3 m r) (perfectShape (m₁ * m₂ * m₃)).size (by
    intro t ht; rw [familyList_all_perfect hm1 hm2 hm3 m r t ht])
  rw [familyList_length, perfectShape_size] at hsz
  exact hsz

private theorem evalU_repA (isGT : Bool) {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (k : Nat) :
    evalU isGT m₁ m₂ m₃ (buildSpine treeZ (List.replicate k (perfectTreeA m₁ m₂ m₃ hm1 (m₁ * m₂ * m₃)))) = .Z := by
  have hA := (perfect_attains_target_triple isGT hm1 hm2 hm3).2.2.2.2.2.1
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, buildSpine, evalU, ih, hA, stepU]
    have ht : isTgt (tgtFin hm1) = true := (isTgt_eq_true_iff hm1 _).mpr rfl
    simp [ht]

private theorem evalM_repA_ne_Y (isGT : Bool) {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (k q : Nat) :
    evalM isGT m₁ m₂ m₃ (buildSpine treeZ (List.replicate k (perfectTreeA m₁ m₂ m₃ hm1 (m₁ * m₂ * m₃)))) (spinePath q) = .D := by
  have hA := (perfect_attains_target_triple isGT hm1 hm2 hm3).2.2.2.2.2.1
  induction k generalizing q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q' => rfl
  | succ k ih =>
    cases q with
    | zero =>
      simp only [List.replicate_succ, buildSpine, spinePath, evalM, evalU_repA isGT hm1 hm2 hm3 k, hA]
      rfl
    | succ q' =>
      simp only [List.replicate_succ, buildSpine, spinePath, evalM, ih q', hA]
      rfl

private theorem evalU_repC_of_O {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (base : Tree (TSym m₁ m₂ m₃)) (hO : evalU true m₁ m₂ m₃ base = .O) (k : Nat) :
    evalU true m₁ m₂ m₃ (buildSpine base (List.replicate k (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃)))) = .O := by
  have hC := (perfect_attains_target_triple true hm1 hm2 hm3).2.2.2.2.2.2.2
  induction k with
  | zero => exact hO
  | succ k ih =>
    simp only [List.replicate_succ, buildSpine, evalU, ih, hC, stepU]
    have ht : isTgt (tgtFin hm3) = true := (isTgt_eq_true_iff hm3 _).mpr rfl
    simp [ht]

private theorem evalM_repC_append (isGT : Bool) {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (base : Tree (TSym m₁ m₂ m₃)) (r q : Nat) :
    evalM isGT m₁ m₂ m₃
      (buildSpine base (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃))))
      (spinePath (r + q)) =
    if evalM isGT m₁ m₂ m₃ base (spinePath q) = .Y then .Y else .D := by
  have hC := (perfect_attains_target_triple isGT hm1 hm2 hm3).2.2.2.2.2.2.2
  have ht : isTgt (tgtFin hm3) = true := (isTgt_eq_true_iff hm3 _).mpr rfl
  induction r with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, buildSpine]
    rcases evalM_Y_or_D isGT m₁ m₂ m₃ base (spinePath q) with h | h <;> simp [h]
  | succ r ih =>
    have hadd : r + 1 + q = (r + q) + 1 := by omega
    rw [hadd]
    simp only [List.replicate_succ, buildSpine, spinePath, evalM, ih, hC]
    split <;> simp [stepU, ht]

private theorem evalM_repC_lt (isGT : Bool) {m₁ m₂ m₃ : Nat} (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (base : Tree (TSym m₁ m₂ m₃)) (r q : Nat) (hq : q < r) :
    evalM isGT m₁ m₂ m₃
      (buildSpine base (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃))))
      (spinePath q) =
    if isGT = true ∧ evalU isGT m₁ m₂ m₃ base = .O then .Y else .D := by
  have hC := (perfect_attains_target_triple isGT hm1 hm2 hm3).2.2.2.2.2.2.2
  have ht : isTgt (tgtFin hm3) = true := (isTgt_eq_true_iff hm3 _).mpr rfl
  induction r generalizing q with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero =>
      simp only [List.replicate_succ, buildSpine, spinePath, evalM, hC]
      cases isGT with
      | false =>
        simp only [Bool.false_eq_true, false_and, ite_false]
        cases evalU false m₁ m₂ m₃ (buildSpine base (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃)))) <;>
          simp [stepM]
      | true =>
        by_cases hO : evalU true m₁ m₂ m₃ base = .O
        · rw [evalU_repC_of_O hm1 hm2 hm3 base hO r]
          simp [hO, stepM, ht]
        · -- Show evalU of repC on base != O (and != Z since C != A)
          have hne : evalU true m₁ m₂ m₃ (buildSpine base (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃)))) ≠ .O := by
            clear hq ih
            induction r with
            | zero => exact hO
            | succ r' ihr' =>
              intro hcontr
              simp only [List.replicate_succ, buildSpine, evalU, stepU_eq_O_iff, hC] at hcontr
              rcases hcontr.2 with ⟨_, hCL, _⟩ | ⟨_, j, hCB, _⟩ | ⟨hO', _⟩
              · cases hCL
              · cases hCB
              · exact ihr' hO'
          simp only [true_and, hO, ite_false]
          cases hcur : evalU true m₁ m₂ m₃ (buildSpine base (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃)))) <;>
            simp_all [stepM]
    | succ q' =>
      simp only [List.replicate_succ, buildSpine, spinePath, evalM, ih q' (by omega), hC]
      split <;> simp [stepU, ht]

-- Exact evaluation of the family for BOTH A_EQ (unit pulse q == r) and A_GT (lower-triangular q <= r)!
theorem familyTree_eval_spine (isGT : Bool) {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r q : Nat) (hr : r ≤ m) (hq : q < m) :
    ansTable isGT m₁ m₂ m₃ (familyTree hm1 hm2 hm3 m r) (some (spinePath q)) =
      if isGT then decide (q ≤ r ∧ r < m) else decide (q = r) := by
  have hB := (perfect_attains_target_triple isGT hm1 hm2 hm3).2.2.2.2.2.2.1
  have htB : isTgt (tgtFin hm2) = true := (isTgt_eq_true_iff hm2 _).mpr rfl
  have hbuild_app : ∀ (b : Tree (TSym m₁ m₂ m₃)) (l₁ l₂ : List (Tree (TSym m₁ m₂ m₃))),
      buildSpine b (l₁ ++ l₂) = buildSpine (buildSpine b l₂) l₁ := by
    intro b l₁ l₂
    induction l₁ with
    | nil => rfl
    | cons x xs ih => simp [buildSpine, ih]
  by_cases hrm : r < m
  · -- r < m: baseB = node cD (repA (m-1-r)) tB, followed by r copies of tC!
    let baseA := buildSpine treeZ (List.replicate (m - 1 - r) (perfectTreeA m₁ m₂ m₃ hm1 (m₁ * m₂ * m₃)))
    let baseB := Tree.node TSym.cD baseA (perfectTreeB m₁ m₂ m₃ hm2 (m₁ * m₂ * m₃))
    have htree : familyTree hm1 hm2 hm3 m r =
        buildSpine baseB (List.replicate r (perfectTreeC m₁ m₂ m₃ hm3 (m₁ * m₂ * m₃))) := by
      unfold familyTree familyList
      simp only [hrm, ite_true, List.append_assoc, hbuild_app]
      rfl
    rw [htree]
    have hA_Z : evalU isGT m₁ m₂ m₃ baseA = .Z := evalU_repA isGT hm1 hm2 hm3 (m - 1 - r)
    have hB_here : evalM isGT m₁ m₂ m₃ baseB (spinePath 0) = .Y := by
      simp [baseB, spinePath, evalM, hA_Z, hB, stepM, htB]
    have hB_gt : ∀ d, evalM isGT m₁ m₂ m₃ baseB (spinePath (d + 1)) = .D := by
      intro d
      simp only [baseB, baseA, spinePath, evalM, evalM_repA_ne_Y isGT hm1 hm2 hm3 (m - 1 - r) d, hB]
      rfl
    have hB_U : evalU isGT m₁ m₂ m₃ baseB = if isGT then .O else .D := by
      cases isGT <;> simp [baseB, evalU, hA_Z, hB, stepU, htB]
    by_cases hqr : q < r
    · have hm := evalM_repC_lt isGT hm1 hm2 hm3 baseB r q hqr
      simp only [ansTable, hm, hB_U]
      cases isGT <;> simp [outState, hqr, hrm, show q ≤ r by omega, show q ≠ r by omega]
    · by_cases hqeq : q = r
      · subst hqeq
        have hm := evalM_repC_append isGT hm1 hm2 hm3 baseB q 0
        simp only [Nat.add_zero, hB_here, ite_true] at hm
        simp only [ansTable, hm, outState]
        cases isGT <;> simp [hrm]
      · have hqgt : r < q := by omega
        have hdecomp : q = r + ((q - r - 1) + 1) := by omega
        rw [hdecomp]
        have hm := evalM_repC_append isGT hm1 hm2 hm3 baseB r ((q - r - 1) + 1)
        rw [hB_gt (q - r - 1)] at hm
        simp only [reduceCtorEq, ite_false] at hm
        simp only [ansTable, hm, outState]
        cases isGT <;> simp [show ¬(r + (q - r - 1 + 1) ≤ r) by omega, show ¬(r + (q - r - 1 + 1) = r) by omega]
  · -- r = m: pure repA!
    have hreq : r = m := by omega
    rw [hreq]
    have htree : familyTree hm1 hm2 hm3 m m =
        buildSpine treeZ (List.replicate m (perfectTreeA m₁ m₂ m₃ hm1 (m₁ * m₂ * m₃))) := by
      unfold familyTree familyList
      simp
    rw [htree]
    simp only [ansTable, evalM_repA_ne_Y isGT hm1 hm2 hm3 m q, outState]
    cases isGT <;> simp [show q ≠ m by omega]

theorem familyTree_pairwise_distinct (isGT : Bool) {m₁ m₂ m₃ : Nat}
    (hm1 : 2 ≤ m₁) (hm2 : 2 ≤ m₂) (hm3 : 2 ≤ m₃)
    (m r₁ r₂ : Nat) (h1 : r₁ ≤ m) (h2 : r₂ ≤ m) (hne : r₁ ≠ r₂) :
    ansTable isGT m₁ m₂ m₃ (familyTree hm1 hm2 hm3 m r₁) ≠
    ansTable isGT m₁ m₂ m₃ (familyTree hm1 hm2 hm3 m r₂) := by
  intro heq
  by_cases hlt : r₁ < r₂
  · have hv := congrFun heq (some (spinePath r₁))
    rw [familyTree_eval_spine isGT hm1 hm2 hm3 m r₁ r₁ h1 (by omega),
        familyTree_eval_spine isGT hm1 hm2 hm3 m r₂ r₁ h2 (by omega)] at hv
    cases isGT with
    | false => simp [show r₁ ≠ r₂ by omega] at hv
    | true =>
      -- At q = r₁, if r₂ = m then lhs = true, rhs = false!
      -- Wait: if r₂ < m, at q = r₁ BOTH r₁ <= r₁ and r₁ <= r₂ are true!
      -- Instead evaluate at q = r₂ (if r₂ < m)!
      clear hv
      by_cases hr2m : r₂ < m
      · have hv2 := congrFun heq (some (spinePath r₂))
        rw [familyTree_eval_spine true hm1 hm2 hm3 m r₁ r₂ h1 hr2m,
            familyTree_eval_spine true hm1 hm2 hm3 m r₂ r₂ h2 hr2m] at hv2
        simp [hr2m, show ¬(r₂ ≤ r₁) by omega] at hv2
      · have hr2eq : r₂ = m := by omega
        have hv1 := congrFun heq (some (spinePath r₁))
        rw [hr2eq] at hv1
        rw [familyTree_eval_spine true hm1 hm2 hm3 m r₁ r₁ h1 (by omega),
            familyTree_eval_spine true hm1 hm2 hm3 m m r₁ (Nat.le_refl m) (by omega)] at hv1
        simp [show r₁ < m by omega] at hv1
  · have hgt : r₂ < r₁ := by omega
    by_cases hr1m : r₁ < m
    · have hv1 := congrFun heq (some (spinePath r₁))
      rw [familyTree_eval_spine isGT hm1 hm2 hm3 m r₁ r₁ h1 hr1m,
          familyTree_eval_spine isGT hm1 hm2 hm3 m r₂ r₁ h2 hr1m] at hv1
      cases isGT <;> simp [hr1m, show r₁ ≠ r₂ by omega, show ¬(r₁ ≤ r₂) by omega] at hv1
    · have hr1eq : r₁ = m := by omega
      have hv2 := congrFun heq (some (spinePath r₂))
      rw [hr1eq] at hv2
      rw [familyTree_eval_spine isGT hm1 hm2 hm3 m m r₂ (Nat.le_refl m) (by omega),
          familyTree_eval_spine isGT hm1 hm2 hm3 m r₂ r₂ h2 (by omega)] at hv2
      cases isGT <;> simp [show r₂ < m by omega, show r₂ ≠ m by omega] at hv2

/-! ## Axiom audit -/
#print axioms all_states_reachable_le_7
#print axioms triple_leaf_congruence
#print axioms target_triple_hs_size_ge
#print axioms perfect_attains_target_triple
#print axioms eq_ansTable_in_global_list
#print axioms gt_ansTable_in_global_list
#print axioms eq_hs_le_prod_at_most_4_tables
#print axioms gt_hs_le_prod_at_most_5_tables
#print axioms familyTree_eval_spine
#print axioms familyTree_pairwise_distinct

end CoprimeTriple

